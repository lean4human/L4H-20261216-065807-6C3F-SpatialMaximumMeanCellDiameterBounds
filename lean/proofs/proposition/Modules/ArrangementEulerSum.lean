import ArrangementEuler

namespace ArrangementIncidence

/-- Sum the vertex–facet identity over all bounded cells of a simple arrangement. -/
theorem twice_total_facets_eq_total_vertices_add_four_cells
    {n : ℕ} {a : Forms605 3 n} {b : Fin n → ℝ} (hSimple : simple605 a b) :
    2 * (∑ s ∈ cells605 a b, (cellFacetIndices a b s).card) =
      (∑ s ∈ cells605 a b,
        let _ := regionVerticesFintype hSimple s
        Fintype.card (RegionVertex (region605 a b s))) + 4 * (cells605 a b).card := by
  classical
  rw [Finset.mul_sum]
  calc
    _ = ∑ s ∈ cells605 a b,
        ((let _ := regionVerticesFintype hSimple s
          Fintype.card (RegionVertex (region605 a b s))) + 4) := by
      apply Finset.sum_congr rfl
      intro s hs
      exact twice_facets_eq_vertices_add_four hSimple hs
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm 4]

end ArrangementIncidence
