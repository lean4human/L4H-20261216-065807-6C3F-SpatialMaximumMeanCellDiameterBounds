import SpatialSignPatterns

namespace SpatialMomentNormals

private theorem pair_nonpos_inside {a b k : ℝ} (ha : a ≤ k) (hb : k ≤ b) :
    eval k (pairDirection a b) ≤ 0 := by
  rw [eval_pairDirection]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (sub_nonpos.mpr hb)

private theorem pair_nonneg_outside {a b k : ℝ} (hab : a ≤ b) (h : k ≤ a ∨ b ≤ k) :
    0 ≤ eval k (pairDirection a b) := by
  rw [eval_pairDirection]
  rcases h with ha | hb
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha) (sub_nonpos.mpr (ha.trans hab))
  · exact mul_nonneg (sub_nonneg.mpr (hab.trans hb)) (sub_nonneg.mpr hb)

private theorem reject_negative_pair {m A B : ℕ} {s : Fin (m+1) → Bool}
    (hCell : s ∈ cells605 (arrangementForms m) (arrangementOffsets m))
    (hA : 1 ≤ A) (hab : A ≤ B) (hB : B ≤ m) (hSafe : 2 ≤ A ∨ B < m)
    (hNeg : ∀ k, 1 ≤ k → k ≤ m → sampleSign m s k = true → k ≤ A ∨ B ≤ k)
    (hPos : ∀ k, 1 ≤ k → k ≤ m → sampleSign m s k = false → A ≤ k ∧ k ≤ B) : False := by
  let q := pairDirection (A : ℝ) (B : ℝ)
  have hNonzero : -q ≠ 0 := by
    intro he
    have h := congrFun he 2
    norm_num [q,pairDirection] at h
  have habR : (A : ℝ) ≤ B := by exact_mod_cast hab
  have hCut := cutValue_pairDirection_ge_half
    (show (1:ℝ) ≤ A ∧ (A:ℝ) ≤ m from ⟨by exact_mod_cast hA,by exact_mod_cast (hab.trans hB)⟩)
    (show (1:ℝ) ≤ B ∧ (B:ℝ) ≤ m from ⟨by exact_mod_cast (hA.trans hab),by exact_mod_cast hB⟩)
    habR (by
      rcases hSafe with he | he
      · exact Or.inl (by exact_mod_cast he)
      · have h : (B : ℝ)+1 ≤ m := by exact_mod_cast he
        exact Or.inr (by linarith))
  have hCutQ : cutValue m (-q) ≤ 0 := by
    rw [← cutForm_apply,map_neg,cutForm_apply]
    change (1/2 : ℝ) ≤ cutValue m q at hCut
    linarith
  apply no_ray_for_cell hCell hNonzero hCutQ
  intro i
  have hi := sampleIndex_bounds i
  have hEval : eval (sampleIndex i) (-q) = -eval (sampleIndex i) q := by
    rw [← sampleForm_apply,map_neg,sampleForm_apply]
  rw [hEval,← sampleSign_at_index s i]
  cases he : sampleSign m s (sampleIndex i)
  · have ⟨hL,hR⟩ := hPos _ hi.1 hi.2 he
    have h := pair_nonpos_inside (by exact_mod_cast hL : (A:ℝ) ≤ sampleIndex i)
      (by exact_mod_cast hR : (sampleIndex i:ℝ) ≤ B)
    simp only [Bool.false_eq_true,ite_false]
    exact neg_nonneg.mpr h
  · have he' := hNeg _ hi.1 hi.2 he
    have h := pair_nonneg_outside habR (k := (sampleIndex i : ℝ)) (by exact_mod_cast he')
    simp only [ite_true]
    exact neg_nonpos.mpr h

theorem exclude_constant_negative {m : ℕ} (hm : 4 ≤ m)
    {s : Fin (m+1) → Bool} (hCell : s ∈ cells605 (arrangementForms m) (arrangementOffsets m))
    (hPattern : ∀ k, 1 ≤ k → k ≤ m → sampleSign m s k = true) : False := by
  apply reject_negative_pair (A := 2) (B := 2) hCell (by omega) le_rfl (by omega) (Or.inl le_rfl)
  · intro k _ _ _
    omega
  · intro k hLo hHi hSign
    have h := hPattern k hLo hHi
    simp_all

theorem exclude_one_toggle {m a : ℕ} (hm : 4 ≤ m)
    {s : Fin (m+1) → Bool} (hCell : s ∈ cells605 (arrangementForms m) (arrangementOffsets m))
    (ha : 1 ≤ a) (hAm : a < m) (t : Bool)
    (hPattern : ∀ k, 1 ≤ k → k ≤ m → sampleSign m s k = if k≤a then t else !t) : False := by
  let r := max 2 a
  have hR₁ : 2 ≤ r := le_max_left _ _
  have hR₂ : a ≤ r := le_max_right _ _
  have hR₃ : r ≤ a+1 := by dsimp [r]; omega
  have hR₄ : r < m := by dsimp [r]; omega
  cases t
  · apply reject_negative_pair (A := 1) (B := r) hCell le_rfl (by omega) hR₄.le (Or.inr hR₄)
    · intro k hLo hHi hSign
      rw [hPattern k hLo hHi] at hSign
      by_cases hk : k≤a
      · simp [hk] at hSign
      · exact Or.inr (by omega)
    · intro k hLo hHi hSign
      rw [hPattern k hLo hHi] at hSign
      by_cases hk : k≤a
      · exact ⟨hLo,hk.trans hR₂⟩
      · simp [hk] at hSign
  · apply reject_negative_pair (A := r) (B := m) hCell (by omega) hR₄.le le_rfl (Or.inl hR₁)
    · intro k hLo hHi hSign
      rw [hPattern k hLo hHi] at hSign
      by_cases hk : k≤a
      · exact Or.inl (hk.trans hR₂)
      · simp [hk] at hSign
    · intro k hLo hHi hSign
      rw [hPattern k hLo hHi] at hSign
      by_cases hk : k≤a
      · simp [hk] at hSign
      · exact ⟨by omega,hHi⟩

theorem exclude_negative_outside {m a b : ℕ} {s : Fin (m+1) → Bool}
    (hCell : s ∈ cells605 (arrangementForms m) (arrangementOffsets m))
    (ha : 1 ≤ a) (hab : a < b) (hb : b < m)
    (hPattern : ∀ k, 1 ≤ k → k ≤ m → sampleSign m s k = if a<k ∧ k≤b then false else true) :
    False := by
  apply reject_negative_pair (A := a) (B := b) hCell ha hab.le hb.le (Or.inr hb)
  · intro k hLo hHi hSign
    rw [hPattern k hLo hHi] at hSign
    by_cases hk : a<k ∧ k≤b
    · simp [hk] at hSign
    · omega
  · intro k hLo hHi hSign
    rw [hPattern k hLo hHi] at hSign
    by_cases hk : a<k ∧ k≤b
    · exact ⟨hk.1.le,hk.2⟩
    · simp [hk] at hSign

theorem exclude_outer_two_gaps {m : ℕ} (hm : 4 ≤ m) {s : Fin (m+1) → Bool}
    (hCell : s ∈ cells605 (arrangementForms m) (arrangementOffsets m))
    (hPattern : ∀ k, 1 ≤ k → k ≤ m → sampleSign m s k = decide (1<k ∧ k<m)) : False := by
  let q := pairDirection 1 (m : ℝ)
  have hQ : q ≠ 0 := by intro he; have h := congrFun he 2; norm_num [q,pairDirection] at h
  have hCut : cutValue m q ≤ 0 := by
    change cutValue m (pairDirection 1 m) ≤ 0
    norm_num [cutValue_pairDirection]
  apply no_ray_for_cell hCell hQ hCut
  intro i
  let k := sampleIndex i
  have hK := sampleIndex_bounds i
  rw [← sampleSign_at_index s i,hPattern _ hK.1 hK.2]
  by_cases he : 1<k ∧ k<m
  · simp only [show 1 < sampleIndex i ∧ sampleIndex i < m from he]
    exact pair_nonpos_inside (by exact_mod_cast hK.1) (by exact_mod_cast hK.2)
  · have hEnds : k=1 ∨ k=m := by change 1 ≤ k ∧ k ≤ m at hK; omega
    simp only [show ¬(1 < sampleIndex i ∧ sampleIndex i < m) from he,
      decide_false,Bool.false_eq_true,ite_false]
    rcases hEnds with h | h
    · apply pair_nonneg_outside (by exact_mod_cast (show 1 ≤ m by omega))
      exact Or.inl (by exact_mod_cast h.le)
    · apply pair_nonneg_outside (by exact_mod_cast (show 1 ≤ m by omega))
      exact Or.inr (by exact_mod_cast h.ge)

end SpatialMomentNormals
