import ArrangementLineOffsets
import ArrangementExtremeTuples

namespace ArrangementIncidence

noncomputable def tupleFromLine {d n : ℕ} {S : Finset (Fin n)} (hS : S.card + 1 = d)
    {i j : Fin n} (hi : i ∉ S) (hj : j ∉ S) (hne : j ≠ i) : ConcurrenceTuple d n := by
  classical
  refine ⟨insert j (insert i S), ?_⟩
  have hNot : j ∉ insert i S := by simp [hne, hj]
  rw [Finset.card_insert_of_notMem hNot, Finset.card_insert_of_notMem hi, hS]

/-- No plane outside the tuple intersects the open segment between its
two vertices on a line shared by d-1 of its planes. -/
def tupleEdgesClear {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : ConcurrenceTuple d n) : Prop :=
  ∀ (S : Finset (Fin n)) (hS : S.card + 1 = d) {i j k : Fin n}
    (hi : i ∉ S) (hj : j ∉ S) (hk : k ∉ S) (hne : j ≠ i),
    tupleFromLine hS hi hj hne = T → k ∉ T.1 →
      lineIntersectionOfOffsets hSimple hS hk b ∉ openSegment ℝ
        (lineIntersectionOfOffsets hSimple hS hi b) (lineIntersectionOfOffsets hSimple hS hj b)

private theorem concurrenceForm_split_of_between {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {S : Finset (Fin n)} (hS : S.card + 1 = d) {i j k : Fin n}
    (hi : i ∉ S) (hj : j ∉ S) (hk : k ∉ S) (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    (hBetween : lineIntersectionOfOffsets hSimple hS hk b ∈ openSegment ℝ
      (lineIntersectionOfOffsets hSimple hS hi b) (lineIntersectionOfOffsets hSimple hS hj b)) :
    concurrenceForm hSimple (tupleFromLine hS hi hj hji) ∈ openSegment ℝ
      (concurrenceForm hSimple (tupleFromLine hS hi hk hki))
      (concurrenceForm hSimple (tupleFromLine hS hk hj hjk)) := by
  obtain ⟨u, v, hu, hv, huv, hPt⟩ := hBetween
  let A := lineOffsetDifference hSimple hS hi hj i
  let B := lineOffsetDifference hSimple hS hi hk i
  let C := lineOffsetDifference hSimple hS hk hj i
  have hAdd (c : Fin n → ℝ) : A c = B c + C c := by
    simp only [A, B, C, lineOffsetDifference_apply]
    ring
  have hY := congrArg (a i) hPt
  simp only [map_add, map_smul, smul_eq_mul] at hY
  have hC : C b = u * A b := by
    simp only [A, C, lineOffsetDifference_apply]
    have hV : v = 1 - u := by linarith
    rw [hV] at hY
    linarith
  have hB : B b = v * A b := by
    nlinarith [hAdd b, hC, congrArg (fun x : ℝ => x * A b) huv]
  have hA0 : A b ≠ 0 := lineOffsetDifference_reference_ne_zero hSimple hS hi hj hi hji
  refine ⟨v, u, hv, hu, by linarith, ?_⟩
  rw [concurrenceForm_eq_lineOffsetDifference hSimple hS hi hj hi hji
      (tupleFromLine hS hi hj hji) rfl,
    concurrenceForm_eq_lineOffsetDifference hSimple hS hi hk hi hki
      (tupleFromLine hS hi hk hki) rfl,
    concurrenceForm_eq_lineOffsetDifference hSimple hS hk hj hi hjk
      (tupleFromLine hS hk hj hjk) rfl]
  apply LinearMap.ext
  intro c
  change v * ((B b)⁻¹ * B c) + u * ((C b)⁻¹ * C c) = (A b)⁻¹ * A c
  rw [hB, hC]
  field_simp [hA0, hu.ne', hv.ne']
  linarith [hAdd c]

theorem tupleEdgesClear_of_extreme {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    {hSimple : simple605 a b} {T : ConcurrenceTuple d n}
    (hExtreme : extremeConcurrenceTuple hSimple T) :
    tupleEdgesClear hSimple T := by
  classical
  intro S hS i j k hi hj hk hji hTuple hK hBetween
  subst T
  have hki : k ≠ i := by
    intro he
    apply hK
    subst k
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self i S)
  have hjk : j ≠ k := by
    intro he
    apply hK
    subst k
    exact Finset.mem_insert_self j _
  have hne : tupleFromLine hS hi hk hki ≠ tupleFromLine hS hi hj hji := by
    intro hEq
    apply hK
    rw [← hEq]
    exact Finset.mem_insert_self k _
  exact extreme_tuple_not_between hExtreme hne
    (concurrenceForm_split_of_between hSimple hS hi hj hk hji hki hjk hBetween)

/-- At least n-d tuples of d+1 planes have all of their open edges free
from intersections with the other planes. -/
theorem card_tupleEdgesClear_ge {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (hd : d ≤ n) :
    n - d ≤ {T : ConcurrenceTuple d n | tupleEdgesClear hSimple T}.ncard :=
  (card_extremeConcurrenceTuple_ge hSimple hd).trans
    (Set.ncard_le_ncard (fun _ hx => tupleEdgesClear_of_extreme hx) (Set.toFinite _))

end ArrangementIncidence
