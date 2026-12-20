import SpatialCutVertices

namespace SpatialMomentNormals

theorem old_vertex_negative_iff {a b c x : ℝ} (hab : a < b) (hbc : b < c) :
    eval x (triplePoint a b c) < -x^3 ↔ x < a ∨ b < x ∧ x < c := by
  have hFactor := eval_triplePoint a b c x
  have hCompare : eval x (triplePoint a b c) < -x^3 ↔
      x^3 + eval x (triplePoint a b c) < 0 := by
    constructor <;> intro h <;> linarith
  rw [hCompare,hFactor]
  rcases lt_trichotomy x a with hxa | rfl | hax
  · have hxb := hxa.trans hab
    have hxc := hxb.trans hbc
    have hNeg := mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr hxa) (sub_neg.mpr hxb)) (sub_neg.mpr hxc)
    simp [hNeg,hxa]
  · simp [hab.not_gt]
  · rcases lt_trichotomy x b with hxb | rfl | hbx
    · have hxc := hxb.trans hbc
      have hPos := mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (sub_pos.mpr hax) (sub_neg.mpr hxb)) (sub_neg.mpr hxc)
      simp [hPos.not_gt,hax.not_gt,hxb.not_gt]
    · simp [hab.not_gt]
    · rcases lt_trichotomy x c with hxc | rfl | hcx
      · have hNeg := mul_neg_of_pos_of_neg
          (mul_pos (sub_pos.mpr hax) (sub_pos.mpr hbx)) (sub_neg.mpr hxc)
        simp [hNeg,hbx,hxc]
      · simp [(hab.trans hbc).not_gt]
      · have hPos := mul_pos (mul_pos (sub_pos.mpr hax) (sub_pos.mpr hbx)) (sub_pos.mpr hcx)
        simp [hPos.not_gt,hax.not_gt,hcx.not_gt]

private theorem pair_factor_negative_iff {a b x : ℝ} (hab : a < b) :
    (x-a)*(x-b) < 0 ↔ a < x ∧ x < b := by
  constructor
  · intro h
    rcases (mul_neg_iff.mp h) with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact ⟨sub_pos.mp ha,sub_neg.mp hb⟩
    · exact False.elim ((hab.trans (sub_pos.mp hb)).not_gt (sub_neg.mp ha))
  · rintro ⟨ha,hb⟩
    exact mul_neg_of_pos_of_neg (sub_pos.mpr ha) (sub_neg.mpr hb)

/-- Apart from the two defining sample planes, a cut vertex is below the
ordinary sample planes strictly between them. The endpoint pair has
its third root to the right and stays above all interior sample planes. -/
theorem cut_vertex_negative_iff {m a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ m) :
    ∃ q : Coefficients, cutValue m q = 1 ∧
      eval a q = -(a : ℝ)^3 ∧ eval b q = -(b : ℝ)^3 ∧
      ∀ x : ℝ, 1 ≤ x → x ≤ m →
        (eval x q < -x^3 ↔ ¬ (a = 1 ∧ b = m) ∧ (a : ℝ) < x ∧ x < (b : ℝ)) := by
  obtain ⟨q,c,hCut,hFactor,hC⟩ := cut_intersection_factor ha hab hb
  have hA := hFactor a
  have hB := hFactor b
  simp only [sub_self,zero_mul] at hA
  simp only [sub_self,mul_zero,zero_mul] at hB
  refine ⟨q,hCut,by linarith,by linarith,?_⟩
  intro x hx1 hxm
  have hCompare : eval x q < -x^3 ↔ x^3 + eval x q < 0 := by
    constructor <;> intro h <;> linarith
  rw [hCompare,hFactor]
  by_cases hEnds : a = 1 ∧ b = m
  · simp [hEnds] at hC ⊢
    have hxa : 0 ≤ x - (a : ℝ) := by simp [hEnds.1,sub_nonneg.mpr hx1]
    have hxb : x - (b : ℝ) ≤ 0 := by
      rw [hEnds.2]
      exact sub_nonpos.mpr hxm
    have hxc := sub_nonpos.mpr (hxm.trans hC.le)
    simpa [hEnds.1,hEnds.2] using
      (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hxa hxb) hxc)
  · simp [hEnds] at hC ⊢
    have hxC := sub_pos.mpr (hC.trans_le hx1)
    have habR : (a : ℝ) < b := by exact_mod_cast hab
    rw [← pair_factor_negative_iff habR, mul_neg_iff]
    simp [hxC,hxC.not_gt]

end SpatialMomentNormals
