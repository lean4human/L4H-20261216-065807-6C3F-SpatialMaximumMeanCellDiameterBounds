import SpatialAlternatingSamples

namespace SpatialMomentNormals

/-- Two distinct real roots determine the remaining monic linear factor. -/
theorem eq_triplePoint_of_two_roots {p : Coefficients} {a b : ℝ} (hab : a ≠ b)
    (ha : a^3 + eval a p = 0) (hb : b^3 + eval b p = 0) :
    p = triplePoint a b (-(a+b)-p 2) := by
  let q := triplePoint a b 0
  have hqa := eval_triplePoint a b 0 a
  have hqb := eval_triplePoint a b 0 b
  simp only [sub_self,mul_zero,zero_mul] at hqa hqb
  have hZeroA : eval a (p-q) = 0 := by
    rw [← sampleForm_apply,map_sub,sampleForm_apply,sampleForm_apply]
    change eval a p-eval a (triplePoint a b 0) = 0
    linarith
  have hZeroB : eval b (p-q) = 0 := by
    rw [← sampleForm_apply,map_sub,sampleForm_apply,sampleForm_apply]
    change eval b p-eval b (triplePoint a b 0) = 0
    linarith
  have he := eq_smul_pairDirection hab hZeroA hZeroB
  have hP : p = q + (p-q) := by module
  calc
    p = q + ((p-q) 2) • pairDirection a b := by
      conv_lhs => rw [hP,he]
    _ = triplePoint a b (-(a+b)-p 2) := by
      funext i
      fin_cases i <;> simp [q,triplePoint,pairDirection,smul_eq_mul] <;> ring

theorem eq_triplePoint_of_two_gaps (p : Coefficients) {a₀ a₁ b₀ b₁ : ℝ}
    (ha : a₀ < a₁) (hb : b₀ < b₁) (hab : a₁ ≤ b₀)
    (hA0 : 0 < a₀^3 + eval a₀ p) (hA1 : a₁^3 + eval a₁ p < 0)
    (hB0 : b₀^3 + eval b₀ p < 0) (hB1 : 0 < b₁^3 + eval b₁ p) :
    ∃ a b c : ℝ, a₀ < a ∧ a < a₁ ∧ b₀ < b ∧ b < b₁ ∧ p = triplePoint a b c := by
  let f (u : ℝ) := u^3 + eval u p
  have hCont : Continuous f := by unfold f eval; fun_prop
  obtain ⟨a,haL,haR,ha0⟩ := root_between hCont ha (Or.inr ⟨hA0,hA1⟩)
  obtain ⟨b,hbL,hbR,hb0⟩ := root_between hCont hb (Or.inl ⟨hB0,hB1⟩)
  have hne := (haR.trans (hab.trans_lt hbL)).ne
  exact ⟨a,b,_,haL,haR,hbL,hbR,eq_triplePoint_of_two_roots hne ha0 hb0⟩

/-- The cut rises uniformly in the two-root direction if one sample
interval stays away from the corresponding endpoint of the arrangement. -/
theorem cutValue_pairDirection_ge_half {m a b : ℝ}
    (ha : 1 ≤ a ∧ a ≤ m) (hb : 1 ≤ b ∧ b ≤ m) (hab : a ≤ b)
    (hSafe : 2 ≤ a ∨ b ≤ m-1) :
    (1/2 : ℝ) ≤ cutValue m (pairDirection a b) := by
  rw [cutValue_pairDirection]
  have hLeft := mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hb.1)
  have hRight := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
  rcases hSafe with hA | hB
  · have h := mul_le_mul (show (1:ℝ) ≤ a-1 by linarith) (show (1:ℝ) ≤ b-1 by linarith)
      (by norm_num : (0:ℝ) ≤ 1) (sub_nonneg.mpr ha.1)
    linarith
  · have h := mul_le_mul (show (1:ℝ) ≤ m-a by linarith) (show (1:ℝ) ≤ m-b by linarith)
      (by norm_num : (0:ℝ) ≤ 1) (sub_nonneg.mpr ha.2)
    linarith

theorem triplePoint_shift_last (a b c c' : ℝ) :
    triplePoint a b c' = triplePoint a b c + (c-c') • pairDirection a b := by
  funext i
  fin_cases i <;> simp [triplePoint,pairDirection,smul_eq_mul] <;> ring

/-- On the bounded side of the cut, the leftmost root cannot escape
when the two interior roots are in nonspecial sampling intervals. -/
theorem lower_bound_exterior_root {m a b c : ℝ}
    (ha : 1 ≤ a ∧ a ≤ m) (hb : 1 ≤ b ∧ b ≤ m) (hab : a ≤ b)
    (hSafe : 2 ≤ a ∨ b ≤ m-1) (hc : c ≤ 1)
    (hCut : cutValue m (triplePoint a b c) ≤ 1) :
    -3-2*m^3 ≤ c := by
  have hDirection := cutValue_pairDirection_ge_half ha hb hab hSafe
  have hA := eval_triplePoint a b 1 1
  simp only [sub_self,mul_zero] at hA
  have hM := eval_triplePoint a b 1 m
  have hMpos := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2))
    (sub_nonneg.mpr (ha.1.trans ha.2))
  have hBase : -1-m^3 ≤ cutValue m (triplePoint a b 1) := by
    change -1-m^3 ≤ eval 1 (triplePoint a b 1)+eval m (triplePoint a b 1)-(-(a+b+1))/2
    linarith [ha.1,hb.1]
  have hMove := congrArg (cutForm m) (triplePoint_shift_last a b 1 c)
  simp only [cutForm_apply,map_add,map_smul,smul_eq_mul] at hMove
  have hDist := mul_le_mul_of_nonneg_left hDirection (sub_nonneg.mpr hc)
  linarith

end SpatialMomentNormals
