import SpatialVertexSigns
import Mathlib.Topology.Order.IntermediateValue

namespace SpatialMomentNormals

theorem root_between {f : ℝ → ℝ} (hf : Continuous f) {l r : ℝ} (h : l < r)
    (hSign : (f l < 0 ∧ 0 < f r) ∨ (0 < f l ∧ f r < 0)) :
    ∃ x : ℝ, l < x ∧ x < r ∧ f x = 0 := by
  have hRoot : 0 ∈ f '' Set.Icc l r := by
    rcases hSign with ⟨hL,hR⟩ | ⟨hL,hR⟩
    · exact intermediate_value_Icc h.le hf.continuousOn ⟨hL.le,hR.le⟩
    · exact intermediate_value_Icc' h.le hf.continuousOn ⟨hR.le,hL.le⟩
  obtain ⟨x,⟨hxL,hxR⟩,hx⟩ := hRoot
  refine ⟨x,lt_of_le_of_ne hxL (fun hEq => ?_),lt_of_le_of_ne hxR (fun hEq => ?_),hx⟩
  · rw [← hEq] at hx
    rcases hSign with ⟨hL,_⟩ | ⟨hL,_⟩ <;> linarith
  · rw [hEq] at hx
    rcases hSign with ⟨_,hR⟩ | ⟨_,hR⟩ <;> linarith

theorem eq_triplePoint_of_roots {q : Coefficients} {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (ha : a^3 + eval a q = 0)
    (hb : b^3 + eval b q = 0) (hc : c^3 + eval c q = 0) : q = triplePoint a b c := by
  apply sub_eq_zero.mp
  apply eq_zero_of_three_zeros hab.ne (hab.trans hbc).ne hbc.ne
  · rw [← sampleForm_apply,map_sub,sampleForm_apply,sampleForm_apply]
    have h := eval_triplePoint a b c a
    simp only [sub_self,zero_mul] at h
    linarith
  · rw [← sampleForm_apply,map_sub,sampleForm_apply,sampleForm_apply]
    have h := eval_triplePoint a b c b
    simp only [sub_self,mul_zero,zero_mul] at h
    linarith
  · rw [← sampleForm_apply,map_sub,sampleForm_apply,sampleForm_apply]
    have h := eval_triplePoint a b c c
    simp only [sub_self,mul_zero] at h
    linarith

/-- Four samples with alternating signs force the three roots into the
three intervening intervals. -/
theorem eq_triplePoint_of_alternating_samples (q : Coefficients)
    {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ < t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ < t₃)
    (h₀ : t₀^3 + eval t₀ q < 0) (h₁ : 0 < t₁^3 + eval t₁ q)
    (h₂ : t₂^3 + eval t₂ q < 0) (h₃ : 0 < t₃^3 + eval t₃ q) :
    ∃ a b c : ℝ, t₀ < a ∧ a < t₁ ∧ t₁ < b ∧ b < t₂ ∧ t₂ < c ∧ c < t₃ ∧
      q = triplePoint a b c := by
  let f (t : ℝ) := t^3 + eval t q
  have hCont : Continuous f := by
    unfold f eval
    fun_prop
  obtain ⟨a,haL,haR,ha⟩ := root_between hCont h₀₁ (Or.inl ⟨h₀,h₁⟩)
  obtain ⟨b,hbL,hbR,hb⟩ := root_between hCont h₁₂ (Or.inr ⟨h₁,h₂⟩)
  obtain ⟨c,hcL,hcR,hc⟩ := root_between hCont h₂₃ (Or.inl ⟨h₂,h₃⟩)
  exact ⟨a,b,c,haL,haR,hbL,hbR,hcL,hcR,
    eq_triplePoint_of_roots (haR.trans hbL) (hbR.trans hcL) ha hb hc⟩

private theorem abs_triplePoint_le {m a b c : ℝ} (hm : 0 ≤ m)
    (ha : 0 ≤ a ∧ a ≤ m) (hb : 0 ≤ b ∧ b ≤ m) (hc : 0 ≤ c ∧ c ≤ m)
    (j : Fin 3) : |triplePoint a b c j| ≤ m^3 + 3*m^2 + 3*m := by
  have hAB := mul_le_mul ha.2 hb.2 hb.1 hm
  have hAC := mul_le_mul ha.2 hc.2 hc.1 hm
  have hBC := mul_le_mul hb.2 hc.2 hc.1 hm
  have hABC := mul_le_mul hAB hc.2 hc.1 (mul_nonneg hm hm)
  have hab := mul_nonneg ha.1 hb.1
  have hac := mul_nonneg ha.1 hc.1
  have hbc := mul_nonneg hb.1 hc.1
  have habc := mul_nonneg hab hc.1
  have hm3 := pow_nonneg hm 3
  fin_cases j
  · change |-(a*b*c)| ≤ _
    rw [abs_neg,abs_of_nonneg habc]
    nlinarith [sq_nonneg m]
  · change |a*b+a*c+b*c| ≤ _
    rw [abs_of_nonneg (by linarith : 0 ≤ a*b+a*c+b*c)]
    nlinarith [sq_nonneg m]
  · change |-(a+b+c)| ≤ _
    rw [abs_neg,abs_of_nonneg (by linarith : 0 ≤ a+b+c)]
    nlinarith [sq_nonneg m]

/-- Any realized sign pattern with four alternating samples defines a
bounded region. This remains true after adding either side of the cut. -/
theorem bounded_of_alternating_samples {m : ℕ} {s : Fin (m+1) → Bool}
    (i₀ i₁ i₂ i₃ : Fin m)
    (h₀₁ : i₀ < i₁) (h₁₂ : i₁ < i₂) (h₂₃ : i₂ < i₃)
    (hs₀ : s i₀.castSucc = true) (hs₁ : s i₁.castSucc = false)
    (hs₂ : s i₂.castSucc = true) (hs₃ : s i₃.castSucc = false)
    (hStrict : ∃ p : Coefficients, ∀ i, if s i then
      arrangementForms m i p < arrangementOffsets m i
      else arrangementOffsets m i < arrangementForms m i p) :
    bounded605 (region605 (arrangementForms m) (arrangementOffsets m) s) := by
  let A := arrangementForms m
  let B := arrangementOffsets m
  let R : ℝ := (m : ℝ)^3 + 3*(m : ℝ)^2 + 3*(m : ℝ)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hlt (i j : Fin m) (h : i < j) : (sampleIndex i : ℝ) < sampleIndex j := by
    exact_mod_cast (Nat.add_lt_add_right (show i.val < j.val from h) 1)
  have hLo : (0 : ℝ) ≤ sampleIndex i₀ := Nat.cast_nonneg _
  have hHi : (sampleIndex i₃ : ℝ) ≤ m := by exact_mod_cast (sampleIndex_bounds i₃).2
  have hBound (p : Coefficients) (hp : ∀ i, if s i then A i p < B i else B i < A i p)
      (j : Fin 3) : |p j| ≤ R := by
    have h₀ : eval (sampleIndex i₀) p < -(sampleIndex i₀ : ℝ)^3 := by
      simpa [A,B,hs₀] using hp i₀.castSucc
    have h₁ : -(sampleIndex i₁ : ℝ)^3 < eval (sampleIndex i₁) p := by
      simpa [A,B,hs₁] using hp i₁.castSucc
    have h₂ : eval (sampleIndex i₂) p < -(sampleIndex i₂ : ℝ)^3 := by
      simpa [A,B,hs₂] using hp i₂.castSucc
    have h₃ : -(sampleIndex i₃ : ℝ)^3 < eval (sampleIndex i₃) p := by
      simpa [A,B,hs₃] using hp i₃.castSucc
    have h01 := hlt i₀ i₁ h₀₁
    have h12 := hlt i₁ i₂ h₁₂
    have h23 := hlt i₂ i₃ h₂₃
    obtain ⟨a,b,c,haLo,haHi,hbLo,hbHi,hcLo,hcHi,rfl⟩ :=
      eq_triplePoint_of_alternating_samples p h01 h12 h23
        (by linarith) (by linarith) (by linarith) (by linarith)
    exact abs_triplePoint_le hm ⟨by linarith,by linarith⟩
      ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ j
  obtain ⟨p,hp⟩ := hStrict
  refine ⟨3*R,fun x hx j => ?_⟩
  let q : Coefficients := (1/2 : ℝ) • (x+p)
  have hQ : ∀ i, if s i then A i q < B i else B i < A i q := by
    intro i
    have hX : if s i then A i x ≤ B i else B i ≤ A i x := hx i
    have hP : if s i then A i p < B i else B i < A i p := hp i
    have hMid : A i q = (A i x + A i p)/2 := by
      simp [q,map_add,smul_eq_mul]
      ring
    rw [hMid]
    cases hSign : s i <;> simp [hSign] at hX hP ⊢ <;> linarith
  have hP := (abs_le.mp (hBound p hp j))
  have hQBound := (abs_le.mp (hBound q hQ j))
  have hMid : q j = (x j + p j)/2 := by
    change (1/2 : ℝ)*(x j+p j) = (x j+p j)/2
    ring
  rw [abs_le]
  constructor <;> linarith

end SpatialMomentNormals
