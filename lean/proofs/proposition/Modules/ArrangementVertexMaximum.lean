import ArrangementIncidence
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

namespace ArrangementIncidence

theorem isClosed_region {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ) (s : Fin n → Bool) :
    IsClosed (region605 a b s) := by
  have hEq : region605 a b s = ⋂ i, {x : E605 d | if s i then a i x ≤ b i else b i ≤ a i x} := by
    ext x
    simp [region605]
  rw [hEq]
  apply isClosed_iInter
  intro i
  have hf := (a i).continuous_of_finiteDimensional
  cases h : s i
  · simpa [h] using isClosed_le continuous_const hf
  · simpa [h] using isClosed_le hf continuous_const

theorem isCompact_region_of_bounded {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    {s : Fin n → Bool} (hB : bounded605 (region605 a b s)) :
    IsCompact (region605 a b s) := by
  obtain ⟨R,hR⟩ := hB
  have hBox : IsCompact (Set.Icc (fun _ : Fin d => -R) (fun _ : Fin d => R)) := isCompact_Icc
  exact hBox.of_isClosed_subset (isClosed_region a b s) (fun x hx =>
    ⟨fun i => (abs_le.mp (hR x hx i)).1,fun i => (abs_le.mp (hR x hx i)).2⟩)

private theorem strictly_convex_sum_sq {d : ℕ} {x y z : E605 d} (hMid : x+x=y+z)
    (hNe : y ≠ z) : 2*(∑ i, x i^2) < (∑ i, y i^2)+(∑ i, z i^2) := by
  obtain ⟨j,hDiff⟩ : ∃ j, y j ≠ z j := by
    by_contra! h
    exact hNe (funext h)
  have hCoord (i : Fin d) : x i+x i = y i+z i := congrFun hMid i
  have hHalf (i : Fin d) : x i = (y i+z i)/2 := by linarith [hCoord i]
  have hTerm (i : Fin d) : 2*x i^2 ≤ y i^2+z i^2 := by
    rw [hHalf]
    nlinarith only [sq_nonneg (y i-z i)]
  have hStrict : 2*x j^2 < y j^2+z j^2 := by
    rw [hHalf]
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hDiff)]
  have hSum := Finset.sum_lt_sum (fun i _ => hTerm i) ⟨j,Finset.mem_univ _,hStrict⟩
  simpa only [← Finset.mul_sum,Finset.sum_add_distrib] using hSum

/-- A linear functional on a nonempty bounded region has a maximizing
vertex. On the maximizing face, maximize the strictly convex sum of squares. -/
theorem exists_vertex_maximizing {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    {s : Fin n → Bool} (hP : bounded605 (region605 a b s)) (hN : (region605 a b s).Nonempty)
    (L : E605 d →ₗ[ℝ] ℝ) :
    ∃ p : E605 d, vertex605 (region605 a b s) p ∧ ∀ q ∈ region605 a b s, L q ≤ L p := by
  let P := region605 a b s
  have hCompact := isCompact_region_of_bounded hP
  have hCont := L.continuous_of_finiteDimensional
  obtain ⟨q,hq,hMax⟩ := hCompact.exists_isMaxOn hN hCont.continuousOn
  let S := P ∩ {v | L v = L q}
  have hS : IsCompact S := hCompact.inter_right (isClosed_eq hCont continuous_const)
  have hNS : S.Nonempty := ⟨q,hq,rfl⟩
  let Q (x : E605 d) : ℝ := ∑ i, x i^2
  have hQ : Continuous Q := by unfold Q; fun_prop
  obtain ⟨x,hx,hMaxSq⟩ := hS.exists_isMaxOn hNS hQ.continuousOn
  refine ⟨x,⟨hx.1,?_⟩,?_⟩
  · intro y hy z hz hMid
    have hLin := congrArg L hMid
    have hX : L x = L q := hx.2
    simp only [map_add,hX] at hLin
    have hyL : L y ≤ L q := hMax hy
    have hzL : L z ≤ L q := hMax hz
    have hyEq : L y = L q := by linarith
    have hzEq : L z = L q := by linarith
    have hyS : y ∈ S := ⟨hy,hyEq⟩
    have hzS : z ∈ S := ⟨hz,hzEq⟩
    by_contra hNe
    have hLt := strictly_convex_sum_sq hMid hNe
    have hY : Q y ≤ Q x := hMaxSq hyS
    have hZ : Q z ≤ Q x := hMaxSq hzS
    change 2*Q x < Q y+Q z at hLt
    linarith
  · intro y hy
    have hX : L x = L q := hx.2
    rw [hX]
    exact hMax hy

end ArrangementIncidence
