import ArrangementEscapingPlaneIncidences
import SpatialTargetReduction

namespace ArrangementIncidence

/-- The line ends and the escaping crossings in each plane supply the
incidence bound sufficient for the spatial average diameter. -/
theorem unboundedVertexIncidence_threshold {n : ℕ} {a : Forms605 3 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (hn : 5 ≤ n) :
    8 * (n : ℝ)^2 - 10 * n ≤ 3 * (unboundedVertexIncidences hSimple : ℝ) := by
  have hBound := unboundedVertexIncidences_ge_pairs_add_planes hSimple (by omega)
  have hPlanes := sum_card_escapingActivePlanes_ge hSimple hn
  have h : 2 * n.choose 2 + 2 * n * (n - 2) ≤ unboundedVertexIncidences hSimple :=
    (Nat.add_le_add_left hPlanes _).trans hBound
  have hTwo : 2 * n.choose 2 = n * (n - 1) := by
    calc
      2 * n.choose 2 = n.descFactorial 2 := by
        simpa only [show Nat.factorial 2 = 2 by decide] using
          (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
      _ = _ := by
        change n.descFactorial (1+1) = _
        rw [Nat.descFactorial_succ]
        simp [Nat.mul_comm]
  rw [hTwo] at h
  have hR : ((n * (n - 1) + 2 * n * (n - 2) : ℕ) : ℝ) ≤
      (unboundedVertexIncidences hSimple : ℝ) := by exact_mod_cast h
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega)] at hR
  apply incidence_threshold_of_quadratic hn
  nlinarith

end ArrangementIncidence
