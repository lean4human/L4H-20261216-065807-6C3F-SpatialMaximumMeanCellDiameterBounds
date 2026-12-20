import SpatialAlternatingSamples

namespace SpatialMomentNormals

/-- Place a root midway inside each of three distinct gaps between sample
planes. This gives one bounded chamber on the old side of the cut. -/
theorem three_gap_cell {m a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c < m) :
    ∃ s ∈ cells605 (arrangementForms m) (arrangementOffsets m),
      s (Fin.last m) = true ∧
      ∀ i : Fin m, s i.castSucc = decide (sampleIndex i ≤ a ∨ b < sampleIndex i ∧ sampleIndex i ≤ c) := by
  classical
  let A : ℝ := (a : ℝ) + 1/2
  let B : ℝ := (b : ℝ) + 1/2
  let C : ℝ := (c : ℝ) + 1/2
  let p := triplePoint A B C
  let s : Fin (m+1) → Bool := Fin.lastCases true
    (fun i => decide (sampleIndex i ≤ a ∨ b < sampleIndex i ∧ sampleIndex i ≤ c))
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hbcR : (b : ℝ) < c := by exact_mod_cast hbc
  have hA : 1 ≤ A ∧ A ≤ (m : ℝ) := by
    have hm : ((a+1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (show a+1 ≤ m by omega)
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
    push_cast at hm
    exact ⟨by dsimp [A]; linarith,by dsimp [A]; linarith⟩
  have hC : 1 ≤ C ∧ C ≤ (m : ℝ) := by
    have hm : ((c+1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (show c+1 ≤ m by omega)
    have hcR : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    push_cast at hm
    exact ⟨by dsimp [C]; linarith,by dsimp [C]; linarith⟩
  have hAB : A < B := by dsimp [A,B]; linarith
  have hBC : B < C := by dsimp [B,C]; linarith
  have hB : 1 ≤ B ∧ B ≤ (m : ℝ) := ⟨hA.1.trans hAB.le,hBC.le.trans hC.2⟩
  have hs (i : Fin m) : s i.castSucc =
      decide (sampleIndex i ≤ a ∨ b < sampleIndex i ∧ sampleIndex i ≤ c) := by simp [s]
  have lower_gap (k l : ℕ) : (k : ℝ) < (l : ℝ)+1/2 ↔ k ≤ l := by
    constructor
    · intro h
      by_contra! hkl
      have h' : ((l+1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
      push_cast at h'
      linarith
    · intro h
      have h' : (k : ℝ) ≤ l := by exact_mod_cast h
      linarith
  have upper_gap (k l : ℕ) : (l : ℝ)+1/2 < (k : ℝ) ↔ l < k := by
    constructor
    · intro h
      by_contra! hkl
      have h' : (k : ℝ) ≤ l := by exact_mod_cast hkl
      linarith
    · intro h
      have h' : ((l+1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
      push_cast at h'
      linarith
  have nonzero_gap (k l : ℕ) : (k : ℝ) - ((l : ℝ)+1/2) ≠ 0 := by
    by_cases h : k ≤ l
    · exact (sub_neg.mpr ((lower_gap k l).mpr h)).ne
    · exact (sub_pos.mpr ((upper_gap k l).mpr (Nat.lt_of_not_ge h))).ne'
  have hStrict : ∀ i, if s i then arrangementForms m i p < arrangementOffsets m i
        else arrangementOffsets m i < arrangementForms m i p := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · rw [hs,arrangementForms_old,arrangementOffsets_old]
      have hNegative := old_vertex_negative_iff (x := (sampleIndex j : ℝ)) hAB hBC
      unfold p
      dsimp [A,B,C] at hNegative
      rw [lower_gap,upper_gap,lower_gap] at hNegative
      by_cases hj : sampleIndex j ≤ a ∨ b < sampleIndex j ∧ sampleIndex j ≤ c
      · simp only [hj,decide_true,ite_true]
        exact hNegative.mpr hj
      · simp only [hj,decide_false,Bool.false_eq_true,ite_false]
        have hNe : eval (sampleIndex j) (triplePoint A B C) ≠ -(sampleIndex j : ℝ)^3 := by
          intro hEq
          have h := eval_triplePoint A B C (sampleIndex j)
          rw [hEq,add_neg_cancel] at h
          exact (mul_ne_zero (mul_ne_zero (nonzero_gap (sampleIndex j) a)
            (nonzero_gap (sampleIndex j) b)) (nonzero_gap (sampleIndex j) c)) h.symm
        exact lt_of_le_of_ne (le_of_not_gt (fun h => hj (hNegative.mp h))) hNe.symm
    · simpa [s,p] using (cutValue_triplePoint_lt_zero hA hB hC).trans (by norm_num : (0 : ℝ) < 1)
  let i₀ : Fin m := ⟨0,by omega⟩
  let i₁ : Fin m := ⟨a,by omega⟩
  let i₂ : Fin m := ⟨b,by omega⟩
  let i₃ : Fin m := ⟨c,hc⟩
  have hBound := bounded_of_alternating_samples i₀ i₁ i₂ i₃
    (show (0 : ℕ) < a by omega) hab hbc
    (by rw [hs]; simp [sampleIndex,i₀,ha])
    (by rw [hs]; simp [sampleIndex,i₁]; omega)
    (by rw [hs]; simp [sampleIndex,i₂]; omega)
    (by rw [hs]; simp [sampleIndex,i₃]; omega)
    ⟨p,hStrict⟩
  have hCell : s ∈ cells605 (arrangementForms m) (arrangementOffsets m) := by
    simp only [cells605,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨⟨p,hStrict⟩,hBound⟩
  exact ⟨s,hCell,by simp [s],hs⟩

private theorem three_gap_sign_changes {a b c k : ℕ} (hab : a < b) (hbc : b < c) :
    ((k ≤ a ∨ b < k ∧ k ≤ c) ↔ ¬ (k+1 ≤ a ∨ b < k+1 ∧ k+1 ≤ c)) ↔
      k = a ∨ k = b ∨ k = c := by
  omega

/-- The three transition gaps can be recovered uniquely from the signs
on the sample planes. -/
theorem three_gap_indices_unique {m a b c a' b' c' : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c < m)
    (ha' : 1 ≤ a') (hab' : a' < b') (hbc' : b' < c') (hc' : c' < m)
    {s : Fin (m+1) → Bool}
    (hS : ∀ i : Fin m, s i.castSucc = decide (sampleIndex i ≤ a ∨ b < sampleIndex i ∧ sampleIndex i ≤ c))
    (hS' : ∀ i : Fin m, s i.castSucc = decide (sampleIndex i ≤ a' ∨ b' < sampleIndex i ∧ sampleIndex i ≤ c')) :
    a = a' ∧ b = b' ∧ c = c' := by
  have hSign (k : ℕ) (hk : 1 ≤ k) (hm : k ≤ m) :
      (k ≤ a ∨ b < k ∧ k ≤ c) ↔ (k ≤ a' ∨ b' < k ∧ k ≤ c') := by
    let i : Fin m := ⟨k-1,by omega⟩
    have hIndex : sampleIndex i = k := by
      change (k-1)+1 = k
      omega
    have hEq := (hS i).symm.trans (hS' i)
    rw [hIndex] at hEq
    exact ⟨fun h => of_decide_eq_true (hEq.symm.trans (decide_eq_true h)),
      fun h => of_decide_eq_true (hEq.trans (decide_eq_true h))⟩
  have hGaps (k : ℕ) (hk : 1 ≤ k) (hm : k < m) :
      (k = a ∨ k = b ∨ k = c) ↔ (k = a' ∨ k = b' ∨ k = c') := by
    rw [← three_gap_sign_changes hab hbc, ← three_gap_sign_changes hab' hbc']
    rw [hSign k hk (by omega), hSign (k+1) (by omega) (by omega)]
  have haG := (hGaps a ha (by omega)).mp (Or.inl rfl)
  have hbG := (hGaps b (by omega) (by omega)).mp (Or.inr (Or.inl rfl))
  have hcG := (hGaps c (by omega) hc).mp (Or.inr (Or.inr rfl))
  have ha'G := (hGaps a' ha' (by omega)).mpr (Or.inl rfl)
  have hb'G := (hGaps b' (by omega) (by omega)).mpr (Or.inr (Or.inl rfl))
  have hc'G := (hGaps c' (by omega) hc').mpr (Or.inr (Or.inr rfl))
  omega

end SpatialMomentNormals
