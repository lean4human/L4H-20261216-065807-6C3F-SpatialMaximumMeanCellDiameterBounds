import ArrangementFacetDiameter

namespace ArrangementIncidence

/-- The mean-diameter estimate follows from the three remaining counts:
the number of bounded cells, a lower bound on the four-facet cells,
and an upper bound on the total facet incidence count. -/
theorem mean_diameter_le_of_counts
    {n : ℕ} {a : Forms605 3 n} {b : Fin n → ℝ} (hn : 5 ≤ n)
    (hSimple : simple605 a b)
    (hCells : 6 * ((cells605 a b).card : ℝ) =
      ((n : ℝ) - 1) * (n - 2) * (n - 3))
    (hFour : (n : ℝ) - 3 ≤
      (((cells605 a b).filter fun s => (cellFacetIndices a b s).card = 4).card : ℝ))
    (hFacets : 3 * (∑ s ∈ cells605 a b, ((cellFacetIndices a b s).card : ℝ)) +
      (n : ℝ) * (n - 2) + 6 ≤ 3 * n * (n - 2) * (n - 3)) :
    avg605 a b ≤
      3 + 4 * (2 * (n : ℝ)^2 - 16 * n + 21) / (3 * ((n : ℝ) - 1) * (n - 2) * (n - 3)) := by
  classical
  let N : ℝ := n
  let I : ℝ := (cells605 a b).card
  let D : ℝ := ∑ s ∈ cells605 a b, (diam605 (region605 a b s) : ℝ)
  let F : ℝ := ∑ s ∈ cells605 a b, ((cellFacetIndices a b s).card : ℝ)
  let T : ℝ := ((cells605 a b).filter fun s => (cellFacetIndices a b s).card = 4).card
  let P : ℝ := (N - 1) * (N - 2) * (N - 3)
  let Q : ℝ := 2 * N^2 - 16 * N + 21
  change 6 * I = P at hCells
  change N - 3 ≤ T at hFour
  change 3 * F + N * (N - 2) + 6 ≤ 3 * N * (N - 2) * (N - 3) at hFacets
  have hSum : 3 * D + 3 * I + 2 * T ≤ 2 * F := by
    dsimp only [D, I, T, F]
    exact_mod_cast total_diameter_le_facets_with_rounding hSimple
  have hIdentity :
      6 * (N * (N - 2) * (N - 3)) - 2 * (N * (N - 2)) - 12 - 6 * P -
        6 * (N - 3) = 2 * Q := by
    dsimp only [P, Q]
    ring
  have hBound : 9 * D ≤ 27 * I + 2 * Q := by
    linarith only [hSum, hCells, hFour, hFacets, hIdentity]
  have hN : (5 : ℝ) ≤ N := by
    change (5 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hP : 0 < P := by
    dsimp only [P]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hI : 0 < I := by linarith
  change D / I ≤ 3 + 4 * Q / (3 * (N - 1) * (N - 2) * (N - 3))
  rw [show 3 * (N - 1) * (N - 2) * (N - 3) = 3 * P by dsimp only [P]; ring]
  apply (div_le_iff₀ hI).2
  have hScale : (3 + 4 * Q / (3 * P)) * I = 3 * I + 2 * Q / 9 := by
    have hIP : I = P / 6 := by linarith
    rw [hIP]
    field_simp [hP.ne']
    ring
  rw [hScale]
  linarith

end ArrangementIncidence
