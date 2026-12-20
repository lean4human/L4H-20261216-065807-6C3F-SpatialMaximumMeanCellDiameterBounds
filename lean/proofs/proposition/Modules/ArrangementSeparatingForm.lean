import ArrangementLevelConnectivity

namespace ArrangementIncidence

def coordinateForm {d : ℕ} (v : E605 d) : E605 d →ₗ[ℝ] ℝ :=
  ∑ i : Fin d, v i • LinearMap.proj i

theorem coordinateForm_apply {d : ℕ} (v w : E605 d) :
    coordinateForm v w = ∑ i : Fin d, v i * w i := by
  simp [coordinateForm,LinearMap.sum_apply,smul_eq_mul]

theorem coordinateForm_swap {d : ℕ} (v w : E605 d) :
    coordinateForm v w = coordinateForm w v := by
  simp [coordinateForm_apply,mul_comm]

theorem coordinateForm_ne_zero {d : ℕ} {v : E605 d} (hV : v ≠ 0) : coordinateForm v ≠ 0 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hV (funext h)
  intro he
  have hAt := congrArg (fun f : E605 d →ₗ[ℝ] ℝ => f (Pi.single j 1)) he
  simp only [coordinateForm_apply,LinearMap.zero_apply] at hAt
  rw [Finset.sum_eq_single j] at hAt
  · exact hj (by simpa using hAt)
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi,mul_zero]
  · simp

/-- A set with fewer points than the dimension can lie with a fixed
additional point on a proper affine hyperplane. -/
theorem exists_form_constant_on_finite {d : ℕ} {ι : Type*} (S : Finset ι)
    (hCard : S.card < d) (p : ι → E605 d) (x : E605 d) :
    ∃ F : E605 d →ₗ[ℝ] ℝ, F ≠ 0 ∧ ∀ i ∈ S, F (p i) = F x := by
  classical
  let f : E605 d →ₗ[ℝ] (S → ℝ) := LinearMap.pi (fun i : S => coordinateForm (p i-x))
  have hNoninj : ¬ Function.Injective f := by
    intro he
    have hRank := f.finrank_le_finrank_of_injective he
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Fintype.card_coe] at hRank
    omega
  unfold Function.Injective at hNoninj
  push Not at hNoninj
  obtain ⟨u,v,he,hNe⟩ := hNoninj
  let w := u-v
  have hW : f w = 0 := by change f (u-v)=0; rw [map_sub,he,sub_self]
  refine ⟨coordinateForm w,coordinateForm_ne_zero (sub_ne_zero.mpr hNe),fun i hi => ?_⟩
  have h := congrFun hW (⟨i,hi⟩ : S)
  change coordinateForm (p i-x) w = 0 at h
  rw [coordinateForm_swap,map_sub,sub_eq_zero] at h
  exact h

theorem exists_point_with_different_value {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    {s : Fin n → Bool} (hCell : s ∈ cells605 a b) {F : E605 d →ₗ[ℝ] ℝ} (hF : F ≠ 0)
    (level : ℝ) :
    ∃ y ∈ region605 a b s, F y ≠ level := by
  have hStrict := hCell
  simp only [cells605,Finset.mem_filter,Finset.mem_univ,true_and] at hStrict
  obtain ⟨⟨p,hp⟩,_⟩ := hStrict
  have hpMem : p ∈ region605 a b s := by
    intro i
    have h := hp i
    cases he : s i <;> simp [he] at h ⊢ <;> exact h.le
  have hNo (i : Fin n) : a i p ≠ b i := by
    have h := hp i
    cases he : s i <;> simp [he] at h
    · exact h.ne'
    · exact h.ne
  obtain ⟨v,hV⟩ : ∃ v, F v ≠ 0 := by
    by_contra! h
    apply hF
    apply LinearMap.ext
    intro v
    simpa using h v
  obtain ⟨t,ht,hPlus,hMinus⟩ := exists_two_steps_mem_region hpMem v
    (fun i hi => (hNo i hi).elim)
  by_cases he : F (p+t • v)=level
  · refine ⟨p+(-t) • v,hMinus,fun he' => ?_⟩
    rw [map_add,map_smul,smul_eq_mul] at he he'
    exact (mul_ne_zero ht.ne' hV) (by linarith)
  · exact ⟨p+t • v,hPlus,he⟩

end ArrangementIncidence
