import SpatialArrangement

namespace SpatialMomentNormals

/-- At the intersection of the cut with two sample planes, the third
root lies outside the full sample interval. Its side is determined by
whether the selected sample planes are the two endpoint planes. -/
theorem cut_intersection_factor {m a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ m) :
    ∃ q : Coefficients, ∃ c : ℝ,
      cutValue m q = 1 ∧
      (∀ t : ℝ, t^3 + eval t q = (t-a)*(t-b)*(t-c)) ∧
      (if a = 1 ∧ b = m then (m : ℝ) < c else c < 1) := by
  let d := pairDirection a b
  let k : ℝ := if a = 1 ∧ b = m then (m : ℝ) else 1
  let p := triplePoint a b k
  let t := (1-cutValue m p) / cutValue m d
  let q := p + t • d
  have haR : (1 : ℝ) ≤ a ∧ (a : ℝ) ≤ m :=
    ⟨by exact_mod_cast ha, by exact_mod_cast (hab.le.trans hb)⟩
  have hbR : (1 : ℝ) ≤ b ∧ (b : ℝ) ≤ m :=
    ⟨by exact_mod_cast (ha.trans hab.le), by exact_mod_cast hb⟩
  have hmR : (1 : ℝ) ≤ m := haR.1.trans haR.2
  have hk : 1 ≤ k ∧ k ≤ (m : ℝ) := by
    dsimp [k]
    split <;> exact ⟨by linarith,by linarith⟩
  have hP := cutValue_triplePoint_lt_zero haR hbR hk
  change cutValue m p < 0 at hP
  have hNumerator : 0 < 1-cutValue m p := by linarith
  have hD := cutValue_pairDirection_sign ha hab hb
  change (if a = 1 ∧ b = m then cutValue m d = -(1:ℝ)/2 else 0 < cutValue m d) at hD
  have hDen : cutValue m d ≠ 0 := by
    split at hD
    · rw [hD]
      norm_num
    · exact hD.ne'
  refine ⟨q,k-t,?_,?_,?_⟩
  · rw [← cutForm_apply]
    change cutForm m (p + t • d) = 1
    rw [map_add,map_smul,cutForm_apply,cutForm_apply,smul_eq_mul]
    dsimp only [t]
    rw [div_mul_cancel₀ _ hDen]
    ring
  · intro x
    rw [← sampleForm_apply]
    change x^3 + sampleForm x (p + t • d) = _
    rw [map_add,map_smul,sampleForm_apply,sampleForm_apply,smul_eq_mul,← add_assoc]
    unfold p d
    rw [eval_triplePoint,eval_pairDirection]
    ring
  · by_cases hEnds : a = 1 ∧ b = m
    · simp [hEnds] at hD ⊢
      have hT : t < 0 := div_neg_of_pos_of_neg hNumerator (by rw [hD]; norm_num)
      have hkEq : k = (m : ℝ) := ite_eq_left hEnds
      rw [hkEq]
      linarith
    · simp [hEnds] at hD ⊢
      have hT : 0 < t := div_pos hNumerator hD
      have hkEq : k = (1 : ℝ) := ite_eq_right hEnds
      rw [hkEq]
      linarith

end SpatialMomentNormals
