import SpatialAlternatingSamples
import Mathlib.Topology.Order.DenselyOrdered

namespace SpatialMomentNormals

open Filter
open scoped Topology

def cubicValue (p : Coefficients) (u : ℝ) : ℝ := u^3 + eval u p

noncomputable def gapOrientation (i : Fin 3) : ℝ := if i = 1 then -1 else 1

/-- A point with the weak gap signs lies in the compact set of cubics
whose three roots lie in the corresponding closed gaps. -/
theorem roots_mem_closed_gaps (x p : Coefficients) (left right : Fin 3 → ℝ)
    (hWidth : ∀ i, left i < right i)
    (hFirst : right 0 ≤ left 1) (hSecond : right 1 ≤ left 2)
    (hx : ∀ i, gapOrientation i * cubicValue x (left i) ≤ 0 ∧
      0 ≤ gapOrientation i * cubicValue x (right i))
    (hp : ∀ i, gapOrientation i * cubicValue p (left i) < 0 ∧
      0 < gapOrientation i * cubicValue p (right i)) :
    ∃ a ∈ Set.Icc (left 0) (right 0),
      ∃ b ∈ Set.Icc (left 1) (right 1),
      ∃ c ∈ Set.Icc (left 2) (right 2), x = triplePoint a b c := by
  let box := Set.Icc (left 0) (right 0) ×ˢ
    (Set.Icc (left 1) (right 1) ×ˢ Set.Icc (left 2) (right 2))
  let pack (t : ℝ × ℝ × ℝ) := triplePoint t.1 t.2.1 t.2.2
  have hPack : Continuous pack := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun t : ℝ × ℝ × ℝ => -(t.1*t.2.1*t.2.2))
      fun_prop
    · change Continuous (fun t : ℝ × ℝ × ℝ => t.1*t.2.1+t.1*t.2.2+t.2.1*t.2.2)
      fun_prop
    · change Continuous (fun t : ℝ × ℝ × ℝ => -(t.1+t.2.1+t.2.2))
      fun_prop
  have hBox : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let q (t : ℝ) : Coefficients := (1-t) • x+t • p
  have hQ : Continuous q := by
    unfold q
    fun_prop
  have hQZero : q 0 = x := by simp [q]
  have hEval (t u : ℝ) : cubicValue (q t) u =
      (1-t)*cubicValue x u+t*cubicValue p u := by
    unfold cubicValue
    rw [← sampleForm_apply]
    change u^3 + sampleForm u ((1-t) • x+t • p) = _
    rw [map_add,map_smul,map_smul,sampleForm_apply,sampleForm_apply,smul_eq_mul,smul_eq_mul]
    ring
  have hNear : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht'
    exact ⟨ht,ht'⟩
  have hEventually : ∀ᶠ t in 𝓝[>] (0 : ℝ), q t ∈ pack '' box := by
    filter_upwards [hNear] with t ht
    have hRoot (i : Fin 3) : ∃ a, left i < a ∧ a < right i ∧ cubicValue (q t) a = 0 := by
      have hLeft : gapOrientation i * cubicValue (q t) (left i) < 0 := by
        rw [hEval,mul_add,mul_left_comm (gapOrientation i) (1-t),
          mul_left_comm (gapOrientation i) t]
        exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) (hx i).1)
          (mul_neg_of_pos_of_neg ht.1 (hp i).1)
      have hRight : 0 < gapOrientation i * cubicValue (q t) (right i) := by
        rw [hEval,mul_add,mul_left_comm (gapOrientation i) (1-t),
          mul_left_comm (gapOrientation i) t]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) (hx i).2)
          (mul_pos ht.1 (hp i).2)
      have hContinuous : Continuous (fun u => gapOrientation i * cubicValue (q t) u) := by
        unfold cubicValue eval
        fun_prop
      obtain ⟨a,hL,hR,hZero⟩ := root_between hContinuous (hWidth i) (Or.inl ⟨hLeft,hRight⟩)
      have hOrient : gapOrientation i ≠ 0 := by by_cases h : i = 1 <;> simp [gapOrientation,h]
      exact ⟨a,hL,hR,(mul_eq_zero.mp hZero).resolve_left hOrient⟩
    obtain ⟨a,haL,haR,ha⟩ := hRoot 0
    obtain ⟨b,hbL,hbR,hb⟩ := hRoot 1
    obtain ⟨c,hcL,hcR,hc⟩ := hRoot 2
    have hEq := eq_triplePoint_of_roots (haR.trans (hFirst.trans_lt hbL))
      (hbR.trans (hSecond.trans_lt hcL)) ha hb hc
    exact ⟨(a,b,c),⟨⟨haL.le,haR.le⟩,⟨hbL.le,hbR.le⟩,⟨hcL.le,hcR.le⟩⟩,hEq.symm⟩
  have hClosed := (hBox.image hPack).isClosed
  have hxBox : x ∈ pack '' box := by
    rw [← hQZero]
    exact hClosed.mem_of_tendsto (hQ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hEventually
  obtain ⟨⟨a,b,c⟩,⟨ha,hb,hc⟩,hEq⟩ := hxBox
  exact ⟨a,ha,b,hb,c,hc,hEq.symm⟩

end SpatialMomentNormals
