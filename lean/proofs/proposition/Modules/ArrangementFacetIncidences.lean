import ArrangementEulerSum
import ArrangementVertexIncidenceSum
import ArrangementMeanUpperReduction

namespace ArrangementIncidence

/-- Count vertex incidences of all unbounded chambers, with multiplicity. -/
noncomputable def unboundedVertexIncidences {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) : ℕ := by
  classical
  exact ∑ p ∈ arrangementVertices hSimple,
    ((vertexChambers a b p).filter fun s => s ∉ cells605 a b).card

theorem twice_total_facets_add_unbounded_vertices
    {n : ℕ} {a : Forms605 3 n} {b : Fin n → ℝ} (hSimple : simple605 a b) :
    2 * (∑ s ∈ cells605 a b, (cellFacetIndices a b s).card) +
      unboundedVertexIncidences hSimple = 8 * n.choose 3 + 4 * (cells605 a b).card := by
  have hEuler := twice_total_facets_eq_total_vertices_add_four_cells hSimple
  have hInc := total_vertex_incidence_eq hSimple
  unfold unboundedVertexIncidences
  rw [hEuler, Nat.add_right_comm, hInc, show (2 : ℕ)^3 = 8 by decide]

/-- The upper bound follows once there are sufficiently many vertex
incidences with unbounded chambers. The bounded-cell and four-facet-cell
counts are stated on the frozen arrangement's own signs. -/
theorem mean_diameter_le_of_unbounded_vertex_incidences
    {n : ℕ} {a : Forms605 3 n} {b : Fin n → ℝ} (hn : 5 ≤ n)
    (hSimple : simple605 a b)
    (hCells : 6 * ((cells605 a b).card : ℝ) =
      ((n : ℝ) - 1) * (n - 2) * (n - 3))
    (hFour : (n : ℝ) - 3 ≤
      (((cells605 a b).filter fun s => (cellFacetIndices a b s).card = 4).card : ℝ))
    (hUnbounded : 8 * (n : ℝ)^2 - 10 * n ≤ 3 * (unboundedVertexIncidences hSimple : ℝ)) :
    avg605 a b ≤
      3 + 4 * (2 * (n : ℝ)^2 - 16 * n + 21) / (3 * ((n : ℝ) - 1) * (n - 2) * (n - 3)) := by
  refine mean_diameter_le_of_counts hn hSimple hCells hFour ?_
  have hChooseNat : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    calc
      6 * n.choose 3 = n.descFactorial 3 := by
        simpa only [show Nat.factorial 3 = 6 by decide] using
          (Nat.descFactorial_eq_factorial_mul_choose n 3).symm
      _ = _ := by
        change n.descFactorial (2+1) = _
        rw [Nat.descFactorial_succ]
        change (n-2)*n.descFactorial (1+1) = _
        rw [Nat.descFactorial_succ]
        simp
        ring
  have hChoose := congrArg (fun j : ℕ => (j : ℝ)) hChooseNat
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega)] at hChoose
  have hCount : 2 * (∑ s ∈ cells605 a b, ((cellFacetIndices a b s).card : ℝ)) +
      (unboundedVertexIncidences hSimple : ℝ) =
      8 * (n.choose 3 : ℝ) + 4 * ((cells605 a b).card : ℝ) := by
    exact_mod_cast twice_total_facets_add_unbounded_vertices hSimple
  have hIdentity :
      4 * ((n : ℝ) * (n-1) * (n-2)) + 2 * ((n-1 : ℝ) * (n-2) * (n-3)) +
        2 * (n * (n-2)) + 12 - 6 * (n * (n-2) * (n-3)) = 8 * (n : ℝ)^2 - 10 * n := by
    ring
  linarith only [hCells, hUnbounded, hChoose, hCount, hIdentity]

end ArrangementIncidence
