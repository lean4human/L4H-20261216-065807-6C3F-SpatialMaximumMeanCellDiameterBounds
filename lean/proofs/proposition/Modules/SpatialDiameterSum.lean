import SpatialGapWeights
import ArrangementMaximum

namespace SpatialMomentNormals

noncomputable def codeDiameter (m : ℕ) (T : Finset ℕ) : ℕ :=
  if T=∅ then (m+1)/2 else 3-(adjacentGaps T + if T.card=2 then firstGap T else 0)

private theorem codeDiameter_pair {m a b : ℕ} (ha : 1 ≤ a) (hab : a<b) :
    codeDiameter m {a,b} = representativeDiameter (decide (a=1)) (decide (a+1=b)) := by
  have hb : 1 ≠ b := by omega
  unfold codeDiameter
  rw [ite_eq_right (by simp),adjacentGaps_pair hab,ite_eq_left (card_pair_of_lt hab)]
  by_cases hFirst : a=1 <;> by_cases hConse : a+1=b <;>
    simp_all [firstGap,representativeDiameter,eq_comm]

private theorem codeDiameter_triple {m a b c : ℕ} (hab : a<b) (hbc : b<c) :
    codeDiameter m {a,b,c} = representativeDiameter (decide (a+1=b)) (decide (b+1=c)) := by
  by_cases hFirst : a+1=b <;> by_cases hNext : b+1=c <;>
    simp [codeDiameter,card_triple_of_lt hab hbc,adjacentGaps_triple hab hbc,
      representativeDiameter,hFirst,hNext]

theorem cell_diameter_code {m : ℕ} (hm : 4 ≤ m) {s : Fin (m+1) → Bool}
    (hs : s ∈ cells605 (arrangementForms m) (arrangementOffsets m)) :
    diam605 (region605 (arrangementForms m) (arrangementOffsets m) s) =
      codeDiameter m (sampleToggles m s) := by
  rcases (classify_bounded_cells hm).mp hs with rfl | ⟨a,b,ha,hab,hb,hSafe,rfl⟩ |
    ⟨a,b,c,ha,hab,hbc,hc,rfl⟩
  · rw [toggles_shellSigns,diameter_shellSigns hm]
    simp [codeDiameter]
  · rw [toggles_twoGapSigns ha hab hb,two_gap_diameter ha hab hb hSafe,codeDiameter_pair ha hab]
  · rw [toggles_threeGapSigns ha hab hbc hc,diameter_threeGapSigns ha hab hbc hc,codeDiameter_triple hab hbc]

private theorem sum_pair_diameters {m : ℕ} (hm : 4 ≤ m) :
    (∑ T ∈ allGapPairs m, codeDiameter m T)+(m-2)+(m-2) = 3*(m-1).choose 2 := by
  have hAdj : (∑ T ∈ allGapPairs m, adjacentGaps T) = m-2 := by
    simpa [allGapPairs] using sum_adjacentGaps (m := m) (k := 2) le_rfl
  have hFirst := sum_firstGap_pairs hm
  have hCombine :
      (∑ T ∈ allGapPairs m, codeDiameter m T)+(m-2)+(m-2) =
        ∑ T ∈ allGapPairs m, (codeDiameter m T+adjacentGaps T+firstGap T) := by
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hAdj,hFirst]
  rw [hCombine]
  have hCount : (allGapPairs m).card = (m-1).choose 2 := by simp [allGapPairs,sampleGaps]
  calc
    _ = ∑ _T ∈ allGapPairs m, (3 : ℕ) := by
      apply Finset.sum_congr rfl
      intro T hT
      obtain ⟨a,b,ha,hab,_,rfl⟩ := sorted_gapPair hT
      rw [codeDiameter_pair ha hab,adjacentGaps_pair hab]
      have hb : 1 ≠ b := by omega
      by_cases h₀ : a=1 <;> by_cases h₁ : a+1=b <;>
        simp_all [firstGap,representativeDiameter,eq_comm]
    _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul,hCount,Nat.mul_comm]

private theorem sum_triple_diameters (m : ℕ) :
    (∑ T ∈ allGapTriples m, codeDiameter m T)+(m-2)*(m-3) = 3*(m-1).choose 3 := by
  have hAdj : (∑ T ∈ allGapTriples m, adjacentGaps T) = (m-2)*(m-3) := by
    simpa [allGapTriples] using sum_adjacentGaps (m := m) (k := 3) (by decide)
  rw [← hAdj,← Finset.sum_add_distrib]
  have hCount : (allGapTriples m).card = (m-1).choose 3 := by simp [allGapTriples,sampleGaps]
  calc
    _ = ∑ _T ∈ allGapTriples m, (3 : ℕ) := by
      apply Finset.sum_congr rfl
      intro T hT
      obtain ⟨a,b,c,_,hab,hbc,_,rfl⟩ := sorted_gapTriple hT
      rw [codeDiameter_triple hab hbc,adjacentGaps_triple hab hbc]
      by_cases h₀ : a+1=b <;> by_cases h₁ : b+1=c <;> simp [representativeDiameter,h₀,h₁]
    _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul,hCount,Nat.mul_comm]

private theorem sum_code_diameters {m : ℕ} (hm : 4 ≤ m) :
    (∑ T ∈ cellCodes m, codeDiameter m T)+(m-1)*(m-2)+2 =
      3*m.choose 3+(m+1)/2 := by
  classical
  let pairs := (allGapPairs m).erase (outerGapPair m)
  let triples := allGapTriples m
  have hSep : Disjoint pairs triples := by
    rw [Finset.disjoint_left]
    intro T h₂ h₃
    have he₂ := (Finset.mem_powersetCard.mp (Finset.mem_erase.mp h₂).2).2
    have he₃ := (Finset.mem_powersetCard.mp h₃).2
    omega
  have hNone : (∅ : Finset ℕ) ∉ pairs ∪ triples := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · have hc := (Finset.mem_powersetCard.mp (Finset.mem_erase.mp h).2).2
      simp at hc
    · have hc := (Finset.mem_powersetCard.mp h).2
      simp at hc
  have hOuter : codeDiameter m (outerGapPair m) = 2 := by
    unfold outerGapPair
    rw [codeDiameter_pair (by omega) (show 1 < m-1 by omega)]
    simp [representativeDiameter,show 2 ≠ m-1 by omega]
  have hPair : (∑ T ∈ pairs, codeDiameter m T)+2+(m-2)+(m-2) = 3*(m-1).choose 2 := by
    have he := Finset.sum_erase_add (allGapPairs m) (codeDiameter m) (outerGapPair_mem hm)
    change (∑ T ∈ pairs, codeDiameter m T)+codeDiameter m (outerGapPair m) = _ at he
    rw [hOuter] at he
    rw [he]
    exact sum_pair_diameters hm
  have hTrip : (∑ T ∈ triples, codeDiameter m T)+(m-2)*(m-3) = 3*(m-1).choose 3 :=
    sum_triple_diameters m
  have hDef : (m-1)*(m-2) = (m-2)*(m-3)+(m-2)+(m-2) := by
    rw [← show m-3+1+1=m-1 by omega]
    ring
  have hPascal : m.choose 3 = (m-1).choose 2+(m-1).choose 3 := by
    conv_lhs => rw [← show m-1+1=m by omega]
    rw [Nat.choose_succ_succ]
  change (∑ T ∈ insert ∅ (pairs ∪ triples), codeDiameter m T)+(m-1)*(m-2)+2 = _
  rw [Finset.sum_insert hNone,Finset.sum_union hSep,codeDiameter,ite_eq_left rfl,hDef,hPascal]
  omega

/-- The counted construction realizes the exact diameter sum in the
three-dimensional lower bound. -/
theorem total_diameter_constructed {m : ℕ} (hm : 4 ≤ m) :
    (∑ s ∈ cells605 (arrangementForms m) (arrangementOffsets m),
      diam605 (region605 (arrangementForms m) (arrangementOffsets m) s)) +
      (m-1)*(m-2)+2 = 3*m.choose 3+(m+1)/2 := by
  have hSum :
      (∑ s ∈ cells605 (arrangementForms m) (arrangementOffsets m),
        diam605 (region605 (arrangementForms m) (arrangementOffsets m) s)) =
      ∑ T ∈ cellCodes m, codeDiameter m T := by
    classical
    rw [← all_codes hm,Finset.sum_image (cell_codes_inj hm)]
    exact Finset.sum_congr rfl (fun _ hs => cell_diameter_code hm hs)
  rw [hSum]
  exact sum_code_diameters hm

end SpatialMomentNormals
