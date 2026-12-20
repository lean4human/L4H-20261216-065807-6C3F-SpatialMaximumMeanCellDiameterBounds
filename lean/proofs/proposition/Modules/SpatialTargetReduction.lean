import ArrangementChamberCount
import ArrangementFacetIncidences
import ArrangementSimplexCells
import SpatialConstructedAverage

namespace ArrangementIncidence

/-- The frozen upper bound follows from a lower bound on the number
of incidences between vertices and unbounded chambers. -/
theorem spatial_target_of_unbounded_vertex_count
    (unbounded_vertices : ∀ {n : ℕ} {a : Forms605 3 n} {b : Fin n → ℝ},
      5 ≤ n → ∀ hSimple : simple605 a b,
      8 * (n : ℝ)^2 - 10 * n ≤ 3 * (unboundedVertexIncidences hSimple : ℝ)) :
    ∀ n : ℕ, 5 ≤ n → ∃ u : ℝ, maximum605 3 n u ∧
      3 - 6 / ((n : ℝ) - 1) + 6 * (((n / 2 : ℕ) : ℝ) - 2) /
        (((n : ℝ) - 1) * (n - 2) * (n - 3)) ≤ u ∧
      u ≤ 3 + 4 * (2 * (n : ℝ)^2 - 16 * n + 21) /
        (3 * ((n : ℝ) - 1) * (n - 2) * (n - 3)) := by
  intro n hn
  obtain ⟨u, hMax, hLower⟩ := SpatialMomentNormals.maximum_with_target_lower_bound hn
  obtain ⟨a, b, hSimple, hValue⟩ := hMax.2
  refine ⟨u, hMax, hLower, ?_⟩
  rw [← hValue]
  have h3 : 3 ≤ n := by omega
  have hFourNat := card_cells_with_d_add_one_facets_ge hSimple (by decide) h3
  have hFourCast : ((n - 3 : ℕ) : ℝ) ≤
      (((cells605 a b).filter fun s => (cellFacetIndices a b s).card = 4).card : ℝ) := by
    exact_mod_cast hFourNat
  exact mean_diameter_le_of_unbounded_vertex_incidences hn hSimple
    (six_card_cells_three hSimple h3) (by simpa only [Nat.cast_sub h3, Nat.cast_ofNat] using hFourCast)
    (unbounded_vertices hn hSimple)

/-- A simpler sufficient incidence threshold for the frozen target. -/
theorem incidence_threshold_of_quadratic {n : ℕ} (hn : 5 ≤ n) (U : ℝ)
    (hU : 3 * (n : ℝ)^2 - 5 * n ≤ U) : 8 * (n : ℝ)^2 - 10 * n ≤ 3 * U := by
  have h : (5 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity) (sub_nonneg.mpr h)]

end ArrangementIncidence
