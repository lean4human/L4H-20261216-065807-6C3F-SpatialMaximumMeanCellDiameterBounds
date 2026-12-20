import ArrangementCutCount

namespace ArrangementIncidence

/-- General position in a form that also applies to prefixes with fewer
planes than the ambient dimension. -/
def affineGeneralPosition {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ) : Prop :=
  (∀ (T : Finset (Fin n)), T.card ≤ d → ∀ values : Fin n → ℝ,
    ∃ x : E605 d, ∀ i ∈ T, a i x = values i) ∧
  (∀ (T : Finset (Fin n)), T.card = d + 1 → ¬ ∃ x : E605 d, ∀ i ∈ T, a i x = b i)

theorem affineGeneralPosition_of_simple {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (hd : d ≤ n) : affineGeneralPosition a b := by
  classical
  refine ⟨?_, hSimple.2.2⟩
  intro T hT values
  obtain ⟨S, hSub, _, hCard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ T) hT (by simpa using hd)
  let e := activeEvaluationEquiv hSimple (fun _ => false) hCard
  let x := e.symm (fun i => values i)
  refine ⟨x, fun i hi => ?_⟩
  have he := congrFun (e.apply_symm_apply (fun j : S => values j)) (⟨i, hSub hi⟩ : S)
  simpa only [x, e, activeEvaluationEquiv_apply, inwardForm, Bool.false_eq_true, ite_false]
    using he

/-- In positive dimension the prefix-stable general-position predicate
implies the frozen simplicity conditions. -/
theorem simple_of_affineGeneralPosition {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hd : 0 < d) (hPosition : affineGeneralPosition a b) : simple605 a b := by
  classical
  refine ⟨?_, ?_, hPosition.2⟩
  · intro i he
    obtain ⟨x, hx⟩ := hPosition.1 {i} (by rw [Finset.card_singleton]; omega) (fun _ => 1)
    simpa only [he, LinearMap.zero_apply, zero_ne_one] using hx i (Finset.mem_singleton_self i)
  · intro T hT
    let A : E605 d →ₗ[ℝ] (T → ℝ) := LinearMap.pi (fun i : T => a i)
    have hSurj : Function.Surjective A := by
      intro f
      let values (i : Fin n) : ℝ := if hi : i ∈ T then f ⟨i, hi⟩ else 0
      obtain ⟨x, hx⟩ := hPosition.1 T hT.le values
      refine ⟨x, funext fun i => ?_⟩
      change a i x = f i
      simpa only [values, dite_eq_left i.property] using hx i i.property
    have hRank : Module.finrank ℝ (E605 d) = Module.finrank ℝ (T → ℝ) := by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe, hT]
    have hInj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hRank).mpr hSurj
    obtain ⟨x, hx⟩ := hPosition.1 T hT.le b
    refine ⟨x, hx, fun y hy => hInj (funext fun i => ?_)⟩
    change a i y = a i x
    rw [hy i i.property, hx i i.property]

theorem affineGeneralPosition_prefix {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    {F : E605 d →ₗ[ℝ] ℝ} {level : ℝ}
    (hPosition : affineGeneralPosition (Fin.snoc a F) (Fin.snoc b level)) :
    affineGeneralPosition a b := by
  classical
  constructor
  · intro T hT values
    obtain ⟨x, hx⟩ := hPosition.1 (T.map Fin.castSuccEmb) (by simpa using hT) (Fin.snoc values 0)
    refine ⟨x, fun i hi => ?_⟩
    have hs := hx i.castSucc (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    simpa only [Fin.snoc_castSucc] using hs
  · intro T hT
    rintro ⟨x, hx⟩
    apply hPosition.2 (T.map Fin.castSuccEmb) (by simpa using hT)
    refine ⟨x, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    simpa only [Fin.castSuccEmb_apply, Fin.snoc_castSucc] using hx j hj

theorem affineGeneralPosition_last_ne_zero {d n : ℕ} {a : Forms605 (d + 1) n}
    {b : Fin n → ℝ} {F : E605 (d + 1) →ₗ[ℝ] ℝ} {level : ℝ}
    (hPosition : affineGeneralPosition (Fin.snoc a F) (Fin.snoc b level)) : F ≠ 0 := by
  intro he
  obtain ⟨x, hx⟩ := hPosition.1 {Fin.last n} (by simp) (fun _ => 1)
  simpa [he] using hx (Fin.last n) (Finset.mem_singleton_self _)

private theorem card_tuple_with_last {n : ℕ} (T : Finset (Fin n)) :
    (insert (Fin.last n) (T.map Fin.castSuccEmb)).card = T.card + 1 := by
  classical
  rw [Finset.card_insert_of_notMem]
  · exact congrArg (· + 1) (Finset.card_map _)
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    exact Fin.castSucc_ne_last i hi

/-- Cutting a general-position arrangement by its last plane produces
a lower-dimensional arrangement in general position. -/
theorem affineGeneralPosition_slice_of_last {d n : ℕ}
    {a : Forms605 (d + 1) n} {b : Fin n → ℝ}
    {F : E605 (d + 1) →ₗ[ℝ] ℝ} {level : ℝ}
    (hSolve : ∀ (T : Finset (Fin (n + 1))), T.card ≤ d + 1 →
      ∀ values : Fin (n + 1) → ℝ, ∃ x : E605 (d + 1),
        ∀ i ∈ T, (Fin.snoc a F : Forms605 (d + 1) (n + 1)) i x = values i)
    (hNo : ∀ (T : Finset (Fin (n + 1))), Fin.last n ∈ T → T.card = (d + 1) + 1 →
      ¬ ∃ x : E605 (d + 1), ∀ i ∈ T,
        (Fin.snoc a F : Forms605 (d + 1) (n + 1)) i x =
          (Fin.snoc b level : Fin (n + 1) → ℝ) i)
    {p : E605 (d + 1)} (hp : F p = level) (e : E605 d ≃ₗ[ℝ] F.ker) :
    affineGeneralPosition
      (fun i => (a i).comp (F.ker.subtype.comp e.toLinearMap))
      (fun i => b i - a i p) := by
  classical
  constructor
  · intro T hT values
    let U := insert (Fin.last n) (T.map Fin.castSuccEmb)
    have hU : U.card ≤ d + 1 := by
      rw [card_tuple_with_last]
      omega
    obtain ⟨x, hx⟩ := hSolve U hU (Fin.snoc (fun i => values i + a i p) level)
    have hLevel : F x = level := by
      simpa only [Fin.snoc_last] using hx (Fin.last n) (Finset.mem_insert_self _ _)
    let w : F.ker :=
      ⟨x - p, LinearMap.mem_ker.mpr (by rw [map_sub, hLevel, hp, sub_self])⟩
    refine ⟨e.symm w, fun i hi => ?_⟩
    have hX := hx i.castSucc (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
    simp only [Fin.snoc_castSucc] at hX
    change a i (e (e.symm w) : E605 (d + 1)) = values i
    rw [e.apply_symm_apply]
    change a i (x - p) = values i
    rw [map_sub, hX, add_sub_cancel_right]
  · intro T hT
    rintro ⟨z, hz⟩
    let U := insert (Fin.last n) (T.map Fin.castSuccEmb)
    have hU : U.card = (d + 1) + 1 := by rw [card_tuple_with_last, hT]
    apply hNo U (Finset.mem_insert_self _ _) hU
    refine ⟨p + (e z : E605 (d + 1)), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp only [Fin.snoc_last, map_add, hp, LinearMap.mem_ker.mp (e z).property, add_zero]
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      have hZ := hz j hj
      change a j (e z : E605 (d + 1)) = b j - a j p at hZ
      simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc, map_add, hZ]
      ring

theorem affineGeneralPosition_slice {d n : ℕ} {a : Forms605 (d + 1) n} {b : Fin n → ℝ}
    {F : E605 (d + 1) →ₗ[ℝ] ℝ} {level : ℝ}
    (hPosition : affineGeneralPosition (Fin.snoc a F) (Fin.snoc b level))
    {p : E605 (d + 1)} (hp : F p = level) (e : E605 d ≃ₗ[ℝ] F.ker) :
    affineGeneralPosition
      (fun i => (a i).comp (F.ker.subtype.comp e.toLinearMap))
      (fun i => b i - a i p) :=
  affineGeneralPosition_slice_of_last hPosition.1 (fun T _ hT => hPosition.2 T hT) hp e

end ArrangementIncidence
