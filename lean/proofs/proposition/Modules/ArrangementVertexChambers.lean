import ArrangementVertexDirections

namespace ArrangementIncidence

open Filter
open scoped Topology

/-- Every choice of weak signs at an arrangement vertex can be made strict
by moving into the corresponding chamber. -/
theorem exists_strict_sign_point_of_vertex
    {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {s : Fin n → Bool} {p : E605 d} (hp : vertex605 (region605 a b s) p) :
    ∃ x : E605 d, ∀ i, if s i then a i x < b i else b i < a i x := by
  classical
  let T := activePlanes a b p
  have hCard : T.card = d := ((vertex_iff_card_activePlanes hSimple s p).mp hp).2
  let e := activeEvaluationEquiv hSimple s hCard
  let v := e.symm (fun _ => 1)
  have hDirection (i : T) : inwardForm a s i v = 1 := by
    change e (e.symm _) i = _
    rw [e.apply_symm_apply]
  have hWeak := (mem_region_iff_inward a b s p).mp hp.1
  have hOff : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, i ∉ T →
      inwardOffset b s i < inwardForm a s i (p + t • v) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ T
    · exact Eventually.of_forall (fun _ h => (h hi).elim)
    · have hNe : inwardForm a s i p ≠ inwardOffset b s i :=
        fun h => hi ((mem_activePlanes a b p i).mpr ((inward_tight_iff a b s p i).mp h))
      have hAt : inwardOffset b s i < inwardForm a s i p + (0 : ℝ) * inwardForm a s i v := by
        simpa using lt_of_le_of_ne (hWeak i) hNe.symm
      have hCont : Continuous (fun t : ℝ => inwardForm a s i p + t * inwardForm a s i v) :=
        continuous_const.add (continuous_id.mul continuous_const)
      filter_upwards [hCont.continuousAt.eventually (lt_mem_nhds hAt)] with t ht
      intro _
      simpa only [map_add, map_smul, smul_eq_mul] using ht
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hOff
  let t := ε / 2
  have ht : 0 < t := by positivity
  have hIn : t ∈ Metric.ball (0 : ℝ) ε := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using (show t < ε by dsimp [t]; linarith)
  refine ⟨p + t • v, fun i => ?_⟩
  have hStrict : inwardOffset b s i < inwardForm a s i (p + t • v) := by
    by_cases hi : i ∈ T
    · have hEq := (inward_tight_iff a b s p i).mpr ((mem_activePlanes a b p i).mp hi)
      rw [map_add, map_smul, smul_eq_mul, hEq, hDirection ⟨i, hi⟩, mul_one]
      exact lt_add_of_pos_right _ ht
    · exact hBall hIn i hi
  cases hs : s i <;> simpa [inwardOffset, inwardForm, hs] using hStrict

/-- The incident chambers are indexed by all Boolean assignments to the
planes through the vertex. -/
noncomputable def vertexChambers {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ)
    (p : E605 d) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun s => vertex605 (region605 a b s) p

@[simp] theorem mem_vertexChambers {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ)
    (p : E605 d) (s : Fin n → Bool) :
    s ∈ vertexChambers a b p ↔ vertex605 (region605 a b s) p := by
  classical
  simp [vertexChambers]

theorem card_vertexChambers {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {p : E605 d} (hCard : (activePlanes a b p).card = d) :
    (vertexChambers a b p).card = 2 ^ d := by
  classical
  let T := activePlanes a b p
  let restrict (s : vertexChambers a b p) : T → Bool := fun i => s.1 i
  have hSign (s : vertexChambers a b p) (i : Fin n) (hi : i ∉ T) :
      s.1 i = decide (a i p < b i) := by
    have hMem : p ∈ region605 a b s.1 := ((mem_vertexChambers a b p s.1).mp s.2).1
    have hNe : a i p ≠ b i := fun he => hi ((mem_activePlanes a b p i).mpr he)
    have h := hMem i
    cases hs : s.1 i with
    | false =>
      simp only [hs, Bool.false_eq_true, ite_false] at h
      simp [not_lt_of_ge h]
    | true =>
      simp only [hs, ite_true] at h
      simp [lt_of_le_of_ne h hNe]
  have hInj : Function.Injective restrict := by
    intro s u h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · exact congrFun h ⟨i, hi⟩
    · rw [hSign s i hi, hSign u i hi]
  have hSurj : Function.Surjective restrict := by
    intro f
    let s (i : Fin n) : Bool := if hi : i ∈ T then f ⟨i, hi⟩ else decide (a i p < b i)
    have hp : p ∈ region605 a b s := by
      intro i
      by_cases hi : i ∈ T
      · have hEq := (mem_activePlanes a b p i).mp hi
        simp [hEq]
      · by_cases h : a i p < b i
        · simp [s, hi, h, h.le]
        · simp [s, hi, h, le_of_not_gt h]
    have hs : s ∈ vertexChambers a b p := (mem_vertexChambers a b p s).mpr
      ((vertex_iff_card_activePlanes hSimple s p).mpr ⟨hp, hCard⟩)
    refine ⟨⟨s, hs⟩, ?_⟩
    funext i
    simp [restrict, s, i.property]
  have hEquiv := Fintype.card_congr (Equiv.ofBijective restrict ⟨hInj, hSurj⟩)
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hEquiv
  change T.card = d at hCard
  rw [hCard] at hEquiv
  exact hEquiv

end ArrangementIncidence
