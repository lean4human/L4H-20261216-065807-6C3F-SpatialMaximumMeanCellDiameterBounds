import SpatialTwoGapVertices
import ArrangementVertexMaximum

namespace SpatialMomentNormals

open ArrangementIncidence

theorem cell_cut_side {m : ℕ} {s : Fin (m+1) → Bool}
    (hS : s ∈ cells605 (arrangementForms m) (arrangementOffsets m)) :
    s (Fin.last m) = true := by
  have hData := hS
  simp only [cells605,Finset.mem_filter,Finset.mem_univ,true_and] at hData
  obtain ⟨⟨x,hx⟩,hBound⟩ := hData
  have hxWeak : x ∈ region605 (arrangementForms m) (arrangementOffsets m) s := by
    intro i
    have h := hx i
    cases he : s i <;> simp [he] at h ⊢ <;> exact h.le
  by_contra! h
  have hFalse : s (Fin.last m) = false := Bool.eq_false_iff.mpr h
  have hX : 1 < cutValue m x := by simpa [hFalse] using hx (Fin.last m)
  obtain ⟨p,hp,hMax⟩ := exists_vertex_maximizing hBound ⟨x,hxWeak⟩ (cutForm m)
  have hBetter : cutValue m x ≤ cutValue m p := by simpa using hMax x hxWeak
  have hCut : cutValue m p ≠ 1 := by linarith
  have hCard := ((vertex_iff_card_activePlanes (arrangement_simple m) s p).mp hp).2
  have hLabel : (activeLabels m p).card = 3 := by simpa only [activeLabels,Finset.card_map] using hCard
  obtain ⟨A,B,C,hA,hAB,hBC,hC,rfl⟩ := old_coords_of_labels hLabel hCut
  have hNeg := cutValue_triplePoint_lt_zero
    (show (1:ℝ) ≤ A ∧ (A:ℝ) ≤ m from
      ⟨by exact_mod_cast hA,by exact_mod_cast (show A ≤ m by omega)⟩)
    (show (1:ℝ) ≤ B ∧ (B:ℝ) ≤ m from
      ⟨by exact_mod_cast (show 1 ≤ B by omega),by exact_mod_cast (show B ≤ m by omega)⟩)
    (show (1:ℝ) ≤ C ∧ (C:ℝ) ≤ m from
      ⟨by exact_mod_cast (show 1 ≤ C by omega),by exact_mod_cast hC⟩)
  linarith

theorem not_bounded_of_ray {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    {s : Fin n → Bool} {p v : E605 d} (hp : p ∈ region605 a b s) (hv : v ≠ 0)
    (hDir : ∀ i, if s i then a i v ≤ 0 else 0 ≤ a i v) :
    ¬ bounded605 (region605 a b s) := by
  rintro ⟨R,hR⟩
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! he
    exact hv (funext he)
  have hRpos : 0 ≤ R := (abs_nonneg _).trans (hR p hp j)
  let t := (2*R+1)/|v j|
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hP : p+t • v ∈ region605 a b s := by
    intro i
    have hX := show if s i then a i p ≤ b i else b i ≤ a i p from hp i
    have hV := hDir i
    change if s i then a i (p+t • v) ≤ b i else b i ≤ a i (p+t • v)
    rw [map_add,map_smul,smul_eq_mul]
    cases hs : s i <;> simp [hs] at hX hV ⊢
    · linarith [mul_nonneg ht hV]
    · linarith [mul_nonpos_of_nonneg_of_nonpos ht hV]
  have hBound := hR _ hP j
  change |p j+t*v j| ≤ R at hBound
  have hT : |t*v j| ≤ 2*R := by
    have h : |t*v j| = |(p j+t*v j)-p j| := by ring_nf
    rw [h]
    linarith [abs_sub (p j+t*v j) (p j),hR p hp j]
  rw [abs_mul,abs_of_nonneg ht] at hT
  have hMul : t*|v j| = 2*R+1 := div_mul_cancel₀ _ (abs_ne_zero.mpr hj)
  linarith

theorem no_ray_for_cell {m : ℕ} {s : Fin (m+1) → Bool}
    (hs : s ∈ cells605 (arrangementForms m) (arrangementOffsets m))
    {v : Coefficients} (hv : v ≠ 0) (hCut : cutValue m v ≤ 0)
    (hDir : ∀ i : Fin m, if s i.castSucc then eval (sampleIndex i) v ≤ 0
      else 0 ≤ eval (sampleIndex i) v) : False := by
  have hSide := cell_cut_side hs
  simp only [cells605,Finset.mem_filter,Finset.mem_univ,true_and] at hs
  obtain ⟨⟨p,hp⟩,hBound⟩ := hs
  have hpWeak : p ∈ region605 (arrangementForms m) (arrangementOffsets m) s := by
    intro i
    have h := hp i
    cases he : s i <;> simp [he] at h ⊢ <;> exact h.le
  apply not_bounded_of_ray hpWeak hv ?_ hBound
  intro i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
  · simpa only [arrangementForms_old] using hDir j
  · simpa only [hSide,arrangementForms_cut,ite_true] using hCut

end SpatialMomentNormals
