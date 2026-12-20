import ArrangementVertexDirections

namespace ArrangementIncidence

/-- The common point of a full tuple of planes depends linearly on the
offset vector, with the normals fixed. -/
noncomputable def intersectionOfOffsets {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {S : Finset (Fin n)} (hS : S.card = d) :
    (Fin n → ℝ) →ₗ[ℝ] E605 d :=
  (activeEvaluationEquiv hSimple (fun _ => false) hS).symm.toLinearMap.comp
    (LinearMap.pi fun i : S => LinearMap.proj (i : Fin n))

theorem intersectionOfOffsets_apply {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {S : Finset (Fin n)} (hS : S.card = d)
    (c : Fin n → ℝ) {i : Fin n} (hi : i ∈ S) :
    a i (intersectionOfOffsets hSimple hS c) = c i := by
  let e := activeEvaluationEquiv hSimple (fun _ => false) hS
  have he := congrFun (e.apply_symm_apply (fun j : S => c j)) (⟨i, hi⟩ : S)
  change a i ((activeEvaluationEquiv hSimple (fun _ => false) hS).symm
    (fun j : S => c j)) = c i
  simpa only [e, activeEvaluationEquiv_apply, inwardForm, Bool.false_eq_true, ite_false]
    using he

theorem eq_intersectionOfOffsets_of_matches {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {S : Finset (Fin n)} (hS : S.card = d)
    {c : Fin n → ℝ} {p : E605 d} (hp : ∀ i ∈ S, a i p = c i) :
    p = intersectionOfOffsets hSimple hS c := by
  let e := activeEvaluationEquiv hSimple (fun _ => false) hS
  apply e.injective
  funext i
  change a i p = a i (intersectionOfOffsets hSimple hS c)
  rw [hp i i.property, intersectionOfOffsets_apply hSimple hS c i.property]

/-- The signed residual of the additional plane at the point where
the base planes intersect. -/
noncomputable def offsetResidual {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {S : Finset (Fin n)} (hS : S.card = d) (i : Fin n) :
    (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj i - (a i).comp (intersectionOfOffsets hSimple hS)

theorem offsetResidual_eq_zero_iff {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {S : Finset (Fin n)} (hS : S.card = d) (i : Fin n)
    (c : Fin n → ℝ) :
    offsetResidual hSimple hS i c = 0 ↔
      ∃ p : E605 d, ∀ j ∈ insert i S, a j p = c j := by
  classical
  change c i - a i (intersectionOfOffsets hSimple hS c) = 0 ↔ _
  constructor
  · intro h
    refine ⟨intersectionOfOffsets hSimple hS c, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (sub_eq_zero.mp h).symm
    · exact intersectionOfOffsets_apply hSimple hS c hj
  · rintro ⟨p, hp⟩
    have he := eq_intersectionOfOffsets_of_matches hSimple hS
      (fun j hj => hp j (Finset.mem_insert_of_mem hj))
    rw [← he, hp i (Finset.mem_insert_self _ _), sub_self]

theorem offsetResidual_reference_ne_zero {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {S : Finset (Fin n)} (hS : S.card = d) {i : Fin n}
    (hi : i ∉ S) : offsetResidual hSimple hS i b ≠ 0 := by
  classical
  intro he
  apply hSimple.2.2 (insert i S) (by rw [Finset.card_insert_of_notMem hi, hS])
  exact (offsetResidual_eq_zero_iff hSimple hS i b).mp he

/-- Two residuals defining the same concurrence hyperplane agree after
normalization at a common reference offset. -/
theorem linearForms_eq_of_common_zeros_of_value_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f g : V →ₗ[ℝ] ℝ} {b : V} (hf : f b = 1) (hg : g b = 1)
    (hZeros : ∀ x, f x = 0 ↔ g x = 0) : f = g := by
  apply LinearMap.ext
  intro x
  have hF : f (x - f x • b) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, hf, mul_one, sub_self]
  have hG := (hZeros (x - f x • b)).mp hF
  rw [map_sub, map_smul, smul_eq_mul, hg, mul_one] at hG
  exact (sub_eq_zero.mp hG).symm

/-- Normalize the concurrence form to take value one at the given arrangement. -/
noncomputable def normalizedOffsetResidual {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {S : Finset (Fin n)} (hS : S.card = d) (i : Fin n) :
    (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  (offsetResidual hSimple hS i b)⁻¹ • offsetResidual hSimple hS i

theorem normalizedOffsetResidual_reference {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {S : Finset (Fin n)} (hS : S.card = d) {i : Fin n} (hi : i ∉ S) :
    normalizedOffsetResidual hSimple hS i b = 1 := by
  rw [normalizedOffsetResidual, LinearMap.smul_apply, smul_eq_mul,
    inv_mul_cancel₀ (offsetResidual_reference_ne_zero hSimple hS hi)]

theorem normalizedOffsetResidual_eq_of_same_tuple {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {S T : Finset (Fin n)} (hS : S.card = d) (hT : T.card = d) {i j : Fin n}
    (hi : i ∉ S) (hj : j ∉ T) (h : insert i S = insert j T) :
    normalizedOffsetResidual hSimple hS i = normalizedOffsetResidual hSimple hT j := by
  apply linearForms_eq_of_common_zeros_of_value_one
    (normalizedOffsetResidual_reference hSimple hS hi)
    (normalizedOffsetResidual_reference hSimple hT hj)
  intro c
  simp only [normalizedOffsetResidual, LinearMap.smul_apply, smul_eq_mul,
    mul_eq_zero, inv_eq_zero, offsetResidual_reference_ne_zero hSimple hS hi,
    offsetResidual_reference_ne_zero hSimple hT hj, false_or, offsetResidual_eq_zero_iff, h]

theorem offsetResidual_single_of_not_mem_base {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {S : Finset (Fin n)} (hS : S.card = d) (i : Fin n) {j : Fin n} (hj : j ∉ S) :
    offsetResidual hSimple hS i (Pi.single j 1) = (Pi.single j 1 : Fin n → ℝ) i := by
  classical
  have hZero := eq_intersectionOfOffsets_of_matches hSimple hS
    (c := Pi.single j 1) (p := 0) (fun k hk => by
      rw [map_zero, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hk hj)])
  change (Pi.single j 1 : Fin n → ℝ) i -
    a i (intersectionOfOffsets hSimple hS (Pi.single j 1)) = _
  rw [← hZero, map_zero, sub_zero]

/-- Fixing the base planes and varying the additional plane gives
independent concurrence forms, one per index outside the base. -/
theorem anchored_offsetResiduals_independent {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {S : Finset (Fin n)} (hS : S.card = d) :
    LinearIndependent ℝ (fun i : {i : Fin n // i ∉ S} => offsetResidual hSimple hS i) := by
  classical
  apply linearIndependent_iff'.mpr
  intro I c hC i hi
  let test : Fin n → ℝ := Pi.single i.1 1
  have hSum := congrArg (fun f : (Fin n → ℝ) →ₗ[ℝ] ℝ => f test) hC
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply] at hSum
  have hOff (j : {i : Fin n // i ∉ S}) (hj : j ≠ i) :
      offsetResidual hSimple hS j test = 0 := by
    change offsetResidual hSimple hS j (Pi.single i.1 1) = 0
    rw [offsetResidual_single_of_not_mem_base hSimple hS j i.property,
      Pi.single_eq_of_ne (fun h => hj (Subtype.ext h))]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hOff j hj, mul_zero])
    (fun hj => (hj hi).elim)] at hSum
  change c i * offsetResidual hSimple hS i (Pi.single i.1 1) = 0 at hSum
  simpa only [offsetResidual_single_of_not_mem_base hSimple hS i i.property,
    Pi.single_eq_same, mul_one] using hSum

theorem eq_zero_of_zero_full_tuple {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {S : Finset (Fin n)} (hS : S.card = d)
    {x : E605 d} (hx : ∀ i ∈ S, a i x = 0) : x = 0 := by
  have h := eq_intersectionOfOffsets_of_matches hSimple hS (c := 0) hx
  simpa only [map_zero] using h

/-- The coordinates on which a normalized concurrence form has nonzero
coefficients recover its entire tuple. -/
theorem normalizedOffsetResidual_support {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {S : Finset (Fin n)} (hS : S.card = d) {i : Fin n} (hi : i ∉ S) (j : Fin n) :
    normalizedOffsetResidual hSimple hS i (Pi.single j 1) ≠ 0 ↔ j ∈ insert i S := by
  classical
  have hNe := offsetResidual_reference_ne_zero hSimple hS hi
  simp only [normalizedOffsetResidual, LinearMap.smul_apply, smul_eq_mul, mul_ne_zero_iff]
  rw [and_iff_right (inv_ne_zero hNe)]
  by_cases hj : j ∈ insert i S
  · refine iff_of_true (fun h => ?_) hj
    obtain ⟨x, hx⟩ := (offsetResidual_eq_zero_iff hSimple hS i _).mp h
    have hFull : ((insert i S).erase j).card = d := by
      rw [Finset.card_erase_of_mem hj, Finset.card_insert_of_notMem hi, hS, Nat.add_sub_cancel]
    have hX : x = 0 := eq_zero_of_zero_full_tuple hSimple hFull fun k hk => by
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hk
      rw [hx k hm, Pi.single_eq_of_ne hne]
    have hBad := hx j hj
    simp only [hX, map_zero, Pi.single_eq_same, zero_ne_one] at hBad
  · have hjS : j ∉ S := fun h => hj (Finset.mem_insert_of_mem h)
    have hji : i ≠ j := fun h => hj (h ▸ Finset.mem_insert_self i S)
    rw [offsetResidual_single_of_not_mem_base hSimple hS i hjS, Pi.single_eq_of_ne hji]
    simp [hj]

abbrev ConcurrenceTuple (d n : ℕ) := {T : Finset (Fin n) // T.card = d + 1}

private theorem concurrenceTuple_nonempty {d n : ℕ} (T : ConcurrenceTuple d n) : T.1.Nonempty :=
  Finset.card_pos.mp (by rw [T.2]; omega)

/-- A normalized form for each tuple of d+1 planes, independent of
which plane is used as the additional plane. -/
noncomputable def concurrenceForm {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : ConcurrenceTuple d n) : (Fin n → ℝ) →ₗ[ℝ] ℝ := by
  let j := T.1.min' (concurrenceTuple_nonempty T)
  have hj : j ∈ T.1 := Finset.min'_mem _ _
  have hCard : (T.1.erase j).card = d := by
    rw [Finset.card_erase_of_mem hj, T.2, Nat.add_sub_cancel]
  exact normalizedOffsetResidual hSimple hCard j

theorem concurrenceForm_eq_normalizedOffsetResidual {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    (T : ConcurrenceTuple d n) {S : Finset (Fin n)} (hS : S.card = d) (i : Fin n)
    (hi : i ∉ S) (hTuple : insert i S = T.1) :
    concurrenceForm hSimple T = normalizedOffsetResidual hSimple hS i := by
  classical
  unfold concurrenceForm
  apply normalizedOffsetResidual_eq_of_same_tuple hSimple _ hS (Finset.notMem_erase _ _) hi
  rw [Finset.insert_erase (Finset.min'_mem _ _), hTuple]

theorem concurrenceForm_support {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : ConcurrenceTuple d n) (j : Fin n) :
    concurrenceForm hSimple T (Pi.single j 1) ≠ 0 ↔ j ∈ T.1 := by
  classical
  unfold concurrenceForm
  rw [normalizedOffsetResidual_support hSimple _ (Finset.notMem_erase _ _),
    Finset.insert_erase (Finset.min'_mem _ _)]

theorem concurrenceForm_injective {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) : Function.Injective (concurrenceForm hSimple) := by
  intro S T he
  apply Subtype.ext
  ext j
  rw [← concurrenceForm_support hSimple S j, ← concurrenceForm_support hSimple T j, he]

end ArrangementIncidence
