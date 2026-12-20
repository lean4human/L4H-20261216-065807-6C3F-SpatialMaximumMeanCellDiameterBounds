import Target
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace SpatialMomentNormals

abbrev Coefficients := E605 3

def eval (t : ℝ) (q : Coefficients) : ℝ := q 0 + q 1 * t + q 2 * t^2

def pairDirection (a b : ℝ) : Coefficients := ![a*b, -(a+b), 1]

noncomputable def cutValue (m : ℝ) (q : Coefficients) : ℝ := eval 1 q + eval m q - q 2/2

theorem eval_pairDirection (a b t : ℝ) : eval t (pairDirection a b) = (t-a)*(t-b) := by
  simp [eval,pairDirection]
  ring

theorem cutValue_pairDirection (m a b : ℝ) :
    cutValue m (pairDirection a b) = (a-1)*(b-1)+(m-a)*(m-b)-1/2 := by
  unfold cutValue
  rw [eval_pairDirection,eval_pairDirection]
  change (1-a)*(1-b)+(m-a)*(m-b) - 1/2 = _
  ring

/-- Two distinct sample zeros force the quadratic to be a scalar
multiple of the quadratic with those roots. -/
theorem eq_smul_pairDirection {a b : ℝ} (hab : a ≠ b) {q : Coefficients}
    (ha : eval a q = 0) (hb : eval b q = 0) : q = (q 2) • pairDirection a b := by
  have hDifference : (b-a)*(q 1+(b+a)*q 2) = 0 := by
    unfold eval at ha hb
    linear_combination hb-ha
  have hCoeff : q 1 = -(a+b)*q 2 := by
    have h := (mul_eq_zero.mp hDifference).resolve_left (sub_ne_zero.mpr hab.symm)
    linarith [h]
  have hConst : q 0 = q 2*(a*b) := by
    unfold eval at ha
    linear_combination ha-a*hCoeff
  funext j
  fin_cases j
  · exact hConst
  · change q 1 = q 2 * -(a+b)
    rw [hCoeff]
    ring
  · change q 2 = q 2 * 1
    ring

theorem eq_zero_of_three_zeros {a b c : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {q : Coefficients}
    (ha : eval a q = 0) (hb : eval b q = 0) (hc : eval c q = 0) : q = 0 := by
  have h := eq_smul_pairDirection hab ha hb
  have hScaled : eval c ((q 2) • pairDirection a b) = q 2 * eval c (pairDirection a b) := by
    unfold eval
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have hFactor : q 2 * ((c-a)*(c-b)) = 0 := by
    rw [← eval_pairDirection,← hScaled,← h,hc]
  have hq : q 2 = 0 := (mul_eq_zero.mp hFactor).resolve_right
    (mul_ne_zero (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hbc.symm))
  rw [h,hq,zero_smul]

theorem cutValue_pairDirection_sign {m a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ m) :
    if a = 1 ∧ b = m then cutValue m (pairDirection a b) = -(1:ℝ)/2
    else 0 < cutValue m (pairDirection a b) := by
  rw [cutValue_pairDirection]
  by_cases he : a = 1 ∧ b = m
  · rw [ite_eq_left he,he.1,he.2]
    push_cast
    ring
  rw [ite_eq_right he]
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast (ha.trans hab.le)
  have hma : (a : ℝ) ≤ m := by exact_mod_cast (hab.le.trans hb)
  have hmb : (b : ℝ) ≤ m := by exact_mod_cast hb
  by_cases hA : a = 1
  · have hB : b < m := by omega
    have h1 : (1 : ℝ) ≤ (m : ℝ)-a := by
      have h : ((a : ℝ)+1) ≤ m := by exact_mod_cast (show a+1 ≤ m by omega)
      linarith
    have h2 : (1 : ℝ) ≤ (m : ℝ)-b := by
      have h : ((b : ℝ)+1) ≤ m := by exact_mod_cast (show b+1 ≤ m by omega)
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr haR) (sub_nonneg.mpr hbR),
      mul_le_mul h1 h2 (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ (m : ℝ)-a)]
  · have h1 : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
    have h2 : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr hma) (sub_nonneg.mpr hmb),
      mul_le_mul (show (1:ℝ) ≤ a-1 by linarith) (show (1:ℝ) ≤ b-1 by linarith)
        (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ (a : ℝ)-1)]

end SpatialMomentNormals
