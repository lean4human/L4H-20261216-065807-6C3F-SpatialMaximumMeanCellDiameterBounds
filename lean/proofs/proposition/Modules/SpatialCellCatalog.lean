import SpatialUnboundedPatterns
import SpatialTwoGapDiameter
import SpatialShellDiameter

namespace SpatialMomentNormals

def shellSigns (m : ℕ) : Fin (m+1) → Bool := Fin.lastCases true (fun _ => false)

def threeGapSigns (m a b c : ℕ) : Fin (m+1) → Bool :=
  Fin.lastCases true (fun i => decide (sampleIndex i≤a ∨ b<sampleIndex i ∧ sampleIndex i≤c))

private theorem settings_eq {m : ℕ} {s t : Fin (m+1) → Bool}
    (hEnd : s (Fin.last m) = t (Fin.last m))
    (hOld : ∀ i : Fin m, s i.castSucc = t i.castSucc) : s=t := by
  funext i
  refine Fin.lastCases hEnd hOld i

theorem shellSigns_cell {m : ℕ} (hm : 4 ≤ m) :
    shellSigns m ∈ cells605 (arrangementForms m) (arrangementOffsets m) := by
  obtain ⟨s,hS,hCut,hOld⟩ := all_positive_cut_cell (show 3 ≤ m by omega)
  have hs : s = shellSigns m := settings_eq (by simpa [shellSigns] using hCut)
    (by intro i; simpa [shellSigns] using hOld i)
  rwa [← hs]

theorem threeGapSigns_cell {m a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c < m) :
    threeGapSigns m a b c ∈ cells605 (arrangementForms m) (arrangementOffsets m) := by
  obtain ⟨s,hS,hCut,hOld⟩ := three_gap_cell ha hab hbc hc
  have hs : s = threeGapSigns m a b c := settings_eq (by simpa [threeGapSigns] using hCut)
    (by intro i; simpa [threeGapSigns] using hOld i)
  rwa [← hs]

/-- These patterns enumerate every bounded chamber of the constructed
arrangement. The outer two-gap pattern has a ray and is excluded. -/
theorem classify_bounded_cells {m : ℕ} (hm : 4 ≤ m) {s : Fin (m+1) → Bool} :
    s ∈ cells605 (arrangementForms m) (arrangementOffsets m) ↔
      s = shellSigns m ∨
      (∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b < m ∧ (a ≠ 1 ∨ b+1 ≠ m) ∧ s = twoGapSigns m a b) ∨
      (∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧ c < m ∧ s = threeGapSigns m a b c) := by
  constructor
  · intro hCell
    have hCut := cell_cut_side hCell
    rcases sample_sign_patterns hCell with ⟨t,hT⟩ | ⟨a,t,ha,hmA,hT⟩ |
      ⟨a,b,t,ha,hab,hmB,hT⟩ | ⟨a,b,c,ha,hab,hbc,hmC,hT⟩
    · cases t
      · left
        apply settings_eq (by simpa [shellSigns] using hCut)
        intro i
        have hi := sampleIndex_bounds i
        simpa [sampleSign_at_index,shellSigns] using hT _ hi.1 hi.2
      · exact (exclude_constant_negative hm hCell hT).elim
    · exact (exclude_one_toggle hm hCell ha hmA t hT).elim
    · cases t
      · have hP (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
            sampleSign m s k = decide (a<k ∧ k≤b) := by
          by_cases he : a<k ∧ k≤b <;> simpa [he] using hT k hk hkm
        have hSafe : a ≠ 1 ∨ b+1 ≠ m := by
          by_contra! he
          apply exclude_outer_two_gaps hm hCell
          intro k hk hkm
          rw [hP k hk hkm]
          by_cases hk' : 1<k ∧ k<m
          · have hIn : a<k ∧ k≤b := by omega
            simp [hk',hIn]
          · have hOut : ¬ (a<k ∧ k≤b) := by omega
            simp [hk',hOut]
        refine Or.inr (Or.inl ⟨a,b,ha,hab,hmB,hSafe,?_⟩)
        apply settings_eq (by simpa using hCut)
        intro i
        have hi := sampleIndex_bounds i
        simpa [sampleSign_at_index] using hP _ hi.1 hi.2
      · exact (exclude_negative_outside hCell ha hab hmB hT).elim
    · refine Or.inr (Or.inr ⟨a,b,c,ha,hab,hbc,hmC,?_⟩)
      apply settings_eq (by simpa [threeGapSigns] using hCut)
      intro i
      have hi := sampleIndex_bounds i
      simpa [sampleSign_at_index,threeGapSigns] using hT _ hi.1 hi.2
  · rintro (rfl | ⟨a,b,ha,hab,hb,hSafe,rfl⟩ | ⟨a,b,c,ha,hab,hbc,hc,rfl⟩)
    · exact shellSigns_cell hm
    · exact two_gap_cell ha hab hb hSafe
    · exact threeGapSigns_cell ha hab hbc hc

end SpatialMomentNormals
