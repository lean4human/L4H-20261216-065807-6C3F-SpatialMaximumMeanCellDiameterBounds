import SpatialDiameterSum

namespace SpatialMomentNormals

private theorem six_mul_choose_three (m : ℕ) :
    6*m.choose 3 = m*(m-1)*(m-2) := by
  calc
    6*m.choose 3 = m.descFactorial 3 := by
      simpa only [show Nat.factorial 3 = 6 by decide] using
        (Nat.descFactorial_eq_factorial_mul_choose m 3).symm
    _ = m*(m-1)*(m-2) := by
      change m.descFactorial (2+1) = _
      rw [Nat.descFactorial_succ]
      change (m-2)*m.descFactorial (1+1) = _
      rw [Nat.descFactorial_succ]
      simp
      ring

theorem constructed_average {m : ℕ} (hm : 4 ≤ m) :
    avg605 (arrangementForms m) (arrangementOffsets m) =
      3 - 6/(m : ℝ) + 6*((((m+1)/2 : ℕ) : ℝ)-2)/((m : ℝ)*(m-1)*(m-2)) := by
  have hm₁ : 1 ≤ m := by omega
  have hm₂ : 2 ≤ m := by omega
  let C : ℝ := m.choose 3
  let D : ℝ := (∑ s ∈ cells605 (arrangementForms m) (arrangementOffsets m),
    diam605 (region605 (arrangementForms m) (arrangementOffsets m) s) : ℕ)
  let shell : ℝ := ((m+1)/2 : ℕ)
  have hC : C = (m : ℝ)*(m-1)*(m-2)/6 := by
    have h := congrArg (fun j : ℕ => (j : ℝ)) (six_mul_choose_three m)
    push_cast [Nat.cast_sub hm₁,Nat.cast_sub hm₂] at h
    change 6*C = _ at h
    linarith
  have hD : D = 3*C+shell-(m-1:ℝ)*(m-2)-2 := by
    have h := congrArg (fun j : ℕ => (j : ℝ)) (total_diameter_constructed hm)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hm₁,Nat.cast_sub hm₂] at h
    simp only [Nat.cast_one] at h
    change D+(m-1:ℝ)*(m-2)+2 = 3*C+shell at h
    linarith
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (m : ℝ) ≠ 0 := by linarith
  have h₁ : (m : ℝ)-1 ≠ 0 := by linarith
  have h₂ : (m : ℝ)-2 ≠ 0 := by linarith
  rw [avg605,card_cells_constructed hm,← Nat.cast_sum]
  change D/C = 3-6/(m:ℝ)+6*(shell-2)/((m:ℝ)*(m-1)*(m-2))
  rw [hD,hC]
  field_simp
  ring

/-- The maximum is attained and has the lower bound in the frozen target. -/
theorem maximum_with_target_lower_bound {n : ℕ} (hn : 5 ≤ n) :
    ∃ u : ℝ, maximum605 3 n u ∧
      3 - 6/((n : ℝ)-1) + 6*(((n/2 : ℕ) : ℝ)-2)/(((n : ℝ)-1)*(n-2)*(n-3)) ≤ u := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 4 ≤ m := by omega
    obtain ⟨u,hU⟩ := ArrangementIncidence.spatial_maximum_attained (show 0 < m+1 by omega)
    refine ⟨u,hU,?_⟩
    have hBound := hU.1 (arrangementForms m) (arrangementOffsets m) (arrangement_simple m)
    rw [constructed_average hm] at hBound
    simpa [Nat.cast_succ,show (m:ℝ)+1-1=m by ring,
      show (m:ℝ)+1-2=(m:ℝ)-1 by ring,show (m:ℝ)+1-3=(m:ℝ)-2 by ring] using hBound

end SpatialMomentNormals
