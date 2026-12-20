import ArrangementOffsetForms

namespace ArrangementIncidence

private theorem card_insert_line_base {d n : ℕ} {S : Finset (Fin n)} (hS : S.card + 1 = d)
    {i : Fin n} (hi : i ∉ S) : (insert i S).card = d := by
  classical
  rw [Finset.card_insert_of_notMem hi, hS]

/-- Intersect a moving line given by d-1 fixed normals with a moving
plane whose normal is independent of those normals. -/
noncomputable def lineIntersectionOfOffsets {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {S : Finset (Fin n)} (hS : S.card + 1 = d)
    {i : Fin n} (hi : i ∉ S) : (Fin n → ℝ) →ₗ[ℝ] E605 d :=
  intersectionOfOffsets hSimple (card_insert_line_base hS hi)

theorem lineIntersectionOfOffsets_apply {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {S : Finset (Fin n)} (hS : S.card + 1 = d) {i j : Fin n} (hi : i ∉ S)
    (hj : j ∈ insert i S) (c : Fin n → ℝ) :
    a j (lineIntersectionOfOffsets hSimple hS hi c) = c j :=
  intersectionOfOffsets_apply hSimple (card_insert_line_base hS hi) c hj

theorem eq_lineIntersectionOfOffsets_of_matches {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {S : Finset (Fin n)} (hS : S.card + 1 = d) {i : Fin n} (hi : i ∉ S)
    {c : Fin n → ℝ} {p : E605 d} (hp : ∀ j ∈ insert i S, a j p = c j) :
    p = lineIntersectionOfOffsets hSimple hS hi c :=
  eq_intersectionOfOffsets_of_matches hSimple (card_insert_line_base hS hi) hp

/-- A linear coordinate of the displacement along the intersection line. -/
noncomputable def lineOffsetDifference {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {S : Finset (Fin n)} (hS : S.card + 1 = d)
    {i j : Fin n} (hi : i ∉ S) (hj : j ∉ S) (k : Fin n) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  (a k).comp (lineIntersectionOfOffsets hSimple hS hj - lineIntersectionOfOffsets hSimple hS hi)

theorem lineOffsetDifference_apply {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {S : Finset (Fin n)} (hS : S.card + 1 = d)
    {i j : Fin n} (hi : i ∉ S) (hj : j ∉ S) (k : Fin n) (c : Fin n → ℝ) :
    lineOffsetDifference hSimple hS hi hj k c =
      a k (lineIntersectionOfOffsets hSimple hS hj c) -
      a k (lineIntersectionOfOffsets hSimple hS hi c) := by
  simp only [lineOffsetDifference, LinearMap.comp_apply, LinearMap.sub_apply, map_sub]

theorem lineOffsetDifference_eq_zero_iff {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {S : Finset (Fin n)} (hS : S.card + 1 = d)
    {i j k : Fin n} (hi : i ∉ S) (hj : j ∉ S) (hk : k ∉ S) (c : Fin n → ℝ) :
    lineOffsetDifference hSimple hS hi hj k c = 0 ↔
      ∃ x : E605 d, ∀ r ∈ insert j (insert i S), a r x = c r := by
  classical
  let x := lineIntersectionOfOffsets hSimple hS hi c
  let y := lineIntersectionOfOffsets hSimple hS hj c
  rw [lineOffsetDifference_apply]
  change a k y - a k x = 0 ↔ _
  constructor
  · intro he
    have hEq : y = x := by
      have hFull := card_insert_line_base hS hk
      have hXY : y - x = 0 := by
        apply eq_zero_of_zero_full_tuple hSimple hFull
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · simpa only [map_sub] using he
        · rw [map_sub, lineIntersectionOfOffsets_apply hSimple hS hj
            (Finset.mem_insert_of_mem hr), lineIntersectionOfOffsets_apply hSimple hS hi
            (Finset.mem_insert_of_mem hr), sub_self]
      exact sub_eq_zero.mp hXY
    refine ⟨x, fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hr
    · rw [← hEq]
      exact lineIntersectionOfOffsets_apply hSimple hS hj (Finset.mem_insert_self _ _) c
    · exact lineIntersectionOfOffsets_apply hSimple hS hi hr c
  · rintro ⟨z, hz⟩
    have hX : z = x := eq_intersectionOfOffsets_of_matches hSimple (card_insert_line_base hS hi)
      (fun r hr => hz r (Finset.mem_insert_of_mem hr))
    have hY : z = y := by
      apply eq_intersectionOfOffsets_of_matches hSimple (card_insert_line_base hS hj)
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact hz _ (Finset.mem_insert_self _ _)
      · exact hz _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
    rw [← hX, ← hY, sub_self]

theorem lineOffsetDifference_reference_ne_zero {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {S : Finset (Fin n)} (hS : S.card + 1 = d) {i j k : Fin n}
    (hi : i ∉ S) (hj : j ∉ S) (hk : k ∉ S) (hji : j ≠ i) :
    lineOffsetDifference hSimple hS hi hj k b ≠ 0 := by
  classical
  have hNot : j ∉ insert i S := by simp [hji, hj]
  intro he
  apply hSimple.2.2 (insert j (insert i S)) (by rw [Finset.card_insert_of_notMem hNot,
    card_insert_line_base hS hi])
  exact (lineOffsetDifference_eq_zero_iff hSimple hS hi hj hk b).mp he

/-- Differences measured in any nonconstant coordinate along the line
give the same normalized concurrence form. -/
theorem concurrenceForm_eq_lineOffsetDifference {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {S : Finset (Fin n)} (hS : S.card + 1 = d) {i j k : Fin n}
    (hi : i ∉ S) (hj : j ∉ S) (hk : k ∉ S) (hji : j ≠ i)
    (T : ConcurrenceTuple d n) (hT : insert j (insert i S) = T.1) :
    concurrenceForm hSimple T =
      (lineOffsetDifference hSimple hS hi hj k b)⁻¹ • lineOffsetDifference hSimple hS hi hj k := by
  classical
  have hNot : j ∉ insert i S := by simp [hji, hj]
  have hBase := card_insert_line_base hS hi
  have hResidual := offsetResidual_reference_ne_zero hSimple hBase hNot
  have hDiff := lineOffsetDifference_reference_ne_zero hSimple hS hi hj hk hji
  rw [concurrenceForm_eq_normalizedOffsetResidual hSimple T hBase j hNot hT]
  apply linearForms_eq_of_common_zeros_of_value_one (normalizedOffsetResidual_reference hSimple hBase hNot)
  · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hDiff]
  · intro c
    simp only [normalizedOffsetResidual, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero,
      inv_eq_zero, hResidual, hDiff, false_or, offsetResidual_eq_zero_iff,
      lineOffsetDifference_eq_zero_iff hSimple hS hi hj hk]

end ArrangementIncidence
