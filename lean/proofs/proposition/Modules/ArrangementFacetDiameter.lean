import ArrangementEuler
import ArrangementDistanceLayers

namespace ArrangementIncidence

/-- The distance-layer bound written in terms of facets, with the exact rounding
loss when the cell has four facets. -/
theorem three_diameter_add_three_add_four_facet_loss_le_twice_facets
    {n : ℕ} {a : Forms605 3 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hCell : s ∈ cells605 a b) :
    3 * diam605 (region605 a b s) + 3 +
      (if (cellFacetIndices a b s).card = 4 then 2 else 0) ≤
      2 * (cellFacetIndices a b s).card := by
  classical
  have hDiameter := diameter_three_mul_le_vertices hSimple hCell
  have hEuler := twice_facets_eq_vertices_add_four hSimple hCell
  split <;> omega

/-- Sum the diameter bound and count the four-facet cells whose rounding
loss can be included. -/
theorem total_diameter_le_facets_with_rounding
    {n : ℕ} {a : Forms605 3 n} {b : Fin n → ℝ} (hSimple : simple605 a b) :
    3 * (∑ s ∈ cells605 a b, diam605 (region605 a b s)) +
      3 * (cells605 a b).card +
      2 * ((cells605 a b).filter fun s => (cellFacetIndices a b s).card = 4).card ≤
      2 * (∑ s ∈ cells605 a b, (cellFacetIndices a b s).card) := by
  classical
  have hSum := Finset.sum_le_sum (s := cells605 a b)
    (fun s hs => three_diameter_add_three_add_four_facet_loss_le_twice_facets hSimple hs)
  have hLoss :
      (∑ s ∈ cells605 a b, if (cellFacetIndices a b s).card = 4 then (2 : ℕ) else 0) =
        2 * ((cells605 a b).filter fun s => (cellFacetIndices a b s).card = 4).card := by
    rw [← Finset.sum_filter]
    simp [Nat.mul_comm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hLoss, Finset.sum_const,
    Nat.nsmul_eq_mul, Nat.mul_comm _ 3] at hSum
  exact hSum

end ArrangementIncidence
