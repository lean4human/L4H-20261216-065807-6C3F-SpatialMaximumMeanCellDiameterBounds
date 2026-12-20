import SpatialCellCatalog

namespace SpatialMomentNormals

private theorem sampleSign_shell {m k : ℕ} (hk : 1 ≤ k ∧ k ≤ m) :
    sampleSign m (shellSigns m) k = false := by
  let j : Fin m := ⟨k-1,by omega⟩
  have hj : sampleIndex j = k := by change k-1+1=k; omega
  rw [← hj,sampleSign_at_index]
  simp [shellSigns]

private theorem sampleSign_twoGap {m a b k : ℕ} (hk : 1 ≤ k ∧ k ≤ m) :
    sampleSign m (twoGapSigns m a b) k = decide (a<k ∧ k≤b) := by
  let j : Fin m := ⟨k-1,by omega⟩
  have hj : sampleIndex j = k := by change k-1+1=k; omega
  rw [← hj,sampleSign_at_index,twoGapSigns_sample]

private theorem sampleSign_threeGap {m a b c k : ℕ} (hk : 1 ≤ k ∧ k ≤ m) :
    sampleSign m (threeGapSigns m a b c) k = decide (k≤a ∨ b<k ∧ k≤c) := by
  let j : Fin m := ⟨k-1,by omega⟩
  have hj : sampleIndex j = k := by change k-1+1=k; omega
  rw [← hj,sampleSign_at_index]
  simp [threeGapSigns]

theorem toggles_shellSigns (m : ℕ) : sampleToggles m (shellSigns m) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro k h
  obtain ⟨hLo,hHi,hNe⟩ := mem_sampleToggles.mp h
  rw [sampleSign_shell (by omega), sampleSign_shell (by omega)] at hNe
  exact hNe rfl

theorem toggles_twoGapSigns {m a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b < m) :
    sampleToggles m (twoGapSigns m a b) = {a,b} := by
  ext k
  rw [mem_sampleToggles]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  by_cases hK : 1 ≤ k ∧ k < m
  · obtain ⟨hLo,hHi⟩ := hK
    rw [sampleSign_twoGap (by omega),sampleSign_twoGap (by omega)]
    by_cases he : a<k ∧ k≤b <;> by_cases he' : a<k+1 ∧ k+1≤b <;> simp [he,he',hLo,hHi] <;> omega
  · constructor <;> intro h <;> omega

theorem toggles_threeGapSigns {m a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (hc : c < m) : sampleToggles m (threeGapSigns m a b c) = {a,b,c} := by
  ext k
  rw [mem_sampleToggles]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  by_cases hK : 1 ≤ k ∧ k < m
  · obtain ⟨hLo,hHi⟩ := hK
    rw [sampleSign_threeGap (by omega),sampleSign_threeGap (by omega)]
    have hParity (P Q : Prop) [Decidable P] [Decidable Q] : (decide P ≠ decide Q) ↔ (P ↔ ¬Q) := by
      by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]
    rw [hParity]
    omega
  · constructor <;> intro h <;> omega

theorem diameter_shellSigns {m : ℕ} (hm : 4 ≤ m) :
    diam605 (region605 (arrangementForms m) (arrangementOffsets m) (shellSigns m)) =
      (m+1)/2 := by
  apply shellCell_diameter hm <;> simp [shellSigns]

theorem diameter_threeGapSigns {m a b c : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c < m) :
    diam605 (region605 (arrangementForms m) (arrangementOffsets m) (threeGapSigns m a b c)) =
      representativeDiameter (decide (a+1=b)) (decide (b+1=c)) := by
  exact three_gap_diameter ha hab hbc hc (by simp [threeGapSigns])
    (by intro i; simp [threeGapSigns]) (threeGapSigns_cell ha hab hbc hc)

end SpatialMomentNormals
