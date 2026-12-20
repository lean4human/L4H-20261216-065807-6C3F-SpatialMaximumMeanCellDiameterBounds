import ArrangementEdges
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace ArrangementIncidence

def inwardForm {d n : ℕ} (a : Forms605 d n) (s : Fin n → Bool) (i : Fin n) :
    E605 d →ₗ[ℝ] ℝ :=
  if s i then -a i else a i

def inwardOffset {n : ℕ} (b : Fin n → ℝ) (s : Fin n → Bool) (i : Fin n) : ℝ :=
  if s i then -b i else b i

theorem mem_region_iff_inward {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ)
    (s : Fin n → Bool) (p : E605 d) :
    p ∈ region605 a b s ↔ ∀ i, inwardOffset b s i ≤ inwardForm a s i p := by
  change (∀ i, if s i then a i p ≤ b i else b i ≤ a i p) ↔ _
  apply forall_congr'
  intro i
  cases h : s i <;> simp [h,inwardForm,inwardOffset]

theorem inward_tight_iff {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ)
    (s : Fin n → Bool) (p : E605 d) (i : Fin n) :
    inwardForm a s i p = inwardOffset b s i ↔ a i p = b i := by
  cases h : s i <;> simp [h,inwardForm,inwardOffset]

private theorem eval_tight_injective {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} {T : Finset (Fin n)} (hCard : T.card = d) :
    Function.Injective (LinearMap.pi (fun i : T => inwardForm a s i)) := by
  intro u v he
  obtain ⟨p,hP,hUnique⟩ := hSimple.2.1 T hCard
  have hEval (i : Fin n) (hi : i ∈ T) : a i u = a i v := by
    have h := congrFun he ⟨i,hi⟩
    change inwardForm a s i u = inwardForm a s i v at h
    cases hs : s i <;> simpa [inwardForm,hs] using h
  have hSame : p+(u-v) = p := hUnique _ (fun i hi => by
    rw [map_add,map_sub,hEval i hi,sub_self,add_zero,hP i hi])
  exact sub_eq_zero.mp (add_left_cancel (hSame.trans (add_zero p).symm))

/-- At a vertex the signed evaluations on its active planes are linear
coordinates. -/
noncomputable def activeEvaluationEquiv {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (s : Fin n → Bool) {T : Finset (Fin n)} (hCard : T.card = d) :
    E605 d ≃ₗ[ℝ] (T → ℝ) := by
  let L : E605 d →ₗ[ℝ] (T → ℝ) := LinearMap.pi (fun i : T => inwardForm a s i)
  have hF : Module.finrank ℝ (E605 d) = Module.finrank ℝ (T → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Fintype.card_coe,hCard]
  have hI : Function.Injective L := eval_tight_injective hSimple (s := s) hCard
  exact LinearEquiv.ofBijective L
    ⟨hI,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hF).mp hI⟩

@[simp] theorem activeEvaluationEquiv_apply {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (s : Fin n → Bool) {T : Finset (Fin n)} (hCard : T.card = d)
    (v : E605 d) (i : T) :
    activeEvaluationEquiv hSimple s hCard v i = inwardForm a s i v := rfl

/-- If the linear objective increases somewhere in the region, it
increases in one of the feasible coordinate directions at the vertex. -/
theorem improving_coordinate_direction {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} {x y : E605 d}
    (hx : vertex605 (region605 a b s) x) (hy : y ∈ region605 a b s)
    (L : E605 d →ₗ[ℝ] ℝ) (hImprove : L x < L y) :
    ∃ i ∈ activePlanes a b x, ∃ v : E605 d, 0 < L v ∧
      inwardForm a s i v = 1 ∧
      ∀ j ∈ activePlanes a b x, j ≠ i → inwardForm a s j v = 0 := by
  classical
  let T := activePlanes a b x
  have hCard : T.card = d := ((vertex_iff_card_activePlanes hSimple s x).mp hx).2
  let e := activeEvaluationEquiv hSimple s hCard
  let c (i : T) := e (y-x) i
  let v (i : T) := e.symm (Pi.single i 1)
  have hc (i : T) : 0 ≤ c i := by
    have hEq := (inward_tight_iff a b s x i).mpr ((mem_activePlanes a b x i).mp i.property)
    have hY := (mem_region_iff_inward a b s y).mp hy i
    change 0 ≤ inwardForm a s i (y-x)
    rw [map_sub,hEq]
    exact sub_nonneg.mpr hY
  have hE (i j : T) : inwardForm a s j (v i) = (Pi.single i 1 : T → ℝ) j := by
    change e (e.symm _) j = _
    rw [e.apply_symm_apply]
  have hExpand : (∑ i : T, c i • v i) = y-x := by
    apply e.injective
    funext j
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (∑ i : T, c i*(inwardForm a s j (v i))) = c j
    simp_rw [hE]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Pi.single_eq_of_ne hij.symm,mul_zero]
    · simp
  obtain ⟨i,hi⟩ : ∃ i : T, 0 < L (v i) := by
    by_contra! hBad
    have he := congrArg L hExpand
    simp only [map_sum,map_smul,map_sub,smul_eq_mul] at he
    have hNon : (∑ i : T, c i * L (v i)) ≤ 0 :=
      Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hc i) (hBad i))
    linarith
  refine ⟨i,i.property,v i,hi,by rw [hE i i]; simp,?_⟩
  intro j hj hjne
  have hj' : (⟨j,hj⟩ : T) ≠ i := fun he => hjne (congrArg Subtype.val he)
  rw [hE i ⟨j,hj⟩]
  exact Pi.single_eq_of_ne hj' _

end ArrangementIncidence
