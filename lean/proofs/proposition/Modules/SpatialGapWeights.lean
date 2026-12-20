import SpatialCellCounts
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace SpatialMomentNormals

def adjacentGaps (T : Finset ℕ) : ℕ :=
  (T.filter (fun i => i+1 ∈ T)).card

def firstGap (T : Finset ℕ) : ℕ := if 1 ∈ T then 1 else 0

private theorem adjacentGaps_as_sum {m : ℕ} {T : Finset ℕ} (hT : T ⊆ sampleGaps m) :
    adjacentGaps T = ∑ i ∈ Finset.Ico 1 (m-1), if ({i,i+1} : Finset ℕ) ⊆ T then 1 else 0 := by
  rw [← Finset.card_filter]
  unfold adjacentGaps
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_Ico,Finset.insert_subset_iff,Finset.singleton_subset_iff]
  constructor
  · rintro ⟨hi,hj⟩
    have h₁ := hT hi
    have h₂ := hT hj
    simp only [sampleGaps,Finset.mem_Ico] at h₁ h₂
    exact ⟨⟨h₁.1,by omega⟩,hi,hj⟩
  · rintro ⟨_,hi,hj⟩
    exact ⟨hi,hj⟩

theorem sum_adjacentGaps {m k : ℕ} (hk : 2 ≤ k) :
    (∑ T ∈ (sampleGaps m).powersetCard k, adjacentGaps T) =
      (m-2) * (m-3).choose (k-2) := by
  calc
    _ = ∑ T ∈ (sampleGaps m).powersetCard k,
        ∑ i ∈ Finset.Ico 1 (m-1), if ({i,i+1} : Finset ℕ) ⊆ T then 1 else 0 := by
      apply Finset.sum_congr rfl
      exact fun T hT => adjacentGaps_as_sum (Finset.mem_powersetCard.mp hT).1
    _ = ∑ i ∈ Finset.Ico 1 (m-1),
        ((sampleGaps m).powersetCard k |>.filter (fun T => ({i,i+1} : Finset ℕ) ⊆ T)).card := by
      rw [Finset.sum_comm]
      simp_rw [Finset.card_filter]
    _ = ∑ _i ∈ Finset.Ico 1 (m-1), (m-3).choose (k-2) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_Ico.mp hi
      have hSub : ({i,i+1} : Finset ℕ) ⊆ sampleGaps m := by
        intro j hj
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj
        simp only [sampleGaps,Finset.mem_Ico]
        omega
      have hCard := card_pair_of_lt (show i < i+1 by omega)
      rw [Finset.card_filter_powersetCard_subset _ _ _ hSub (by omega),hCard]
      have hG : (sampleGaps m).card = m-1 := by simp [sampleGaps]
      rw [hG,show m-1-2=m-3 by omega]
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,show m-1-1=m-2 by omega]
      rfl

theorem sum_firstGap_pairs {m : ℕ} (hm : 4 ≤ m) :
    (∑ T ∈ allGapPairs m, firstGap T) = m-2 := by
  have hSub : ({1} : Finset ℕ) ⊆ sampleGaps m := by
    simp [sampleGaps,show 1<m by omega]
  have hCard := Finset.card_filter_powersetCard_subset ({1} : Finset ℕ) (sampleGaps m) 2 hSub
    (by simp)
  simp only [Finset.card_singleton,Finset.singleton_subset_iff,Finset.card_filter,
    Nat.reduceSub,Nat.choose_one_right] at hCard
  have hG : (sampleGaps m).card = m-1 := by simp [sampleGaps]
  rw [hG,show m-1-1=m-2 by omega] at hCard
  exact hCard

theorem adjacentGaps_pair {a b : ℕ} (hab : a<b) :
    adjacentGaps {a,b} = if a+1=b then 1 else 0 := by
  have ha : a+1 ∈ ({a,b} : Finset ℕ) ↔ a+1=b := by simp
  have hb : b+1 ∉ ({a,b} : Finset ℕ) := by simp [show b+1≠a by omega]
  rw [adjacentGaps,Finset.card_filter,Finset.sum_insert (by simpa using hab.ne),
    Finset.sum_singleton,ite_eq_right hb]
  simp [ha]

theorem adjacentGaps_triple {a b c : ℕ} (hab : a<b) (hbc : b<c) :
    adjacentGaps {a,b,c} = (if a+1=b then 1 else 0)+(if b+1=c then 1 else 0) := by
  have ha : a+1 ∈ ({a,b,c} : Finset ℕ) ↔ a+1=b := by simp [show a+1≠c by omega]
  have hb : b+1 ∈ ({a,b,c} : Finset ℕ) ↔ b+1=c := by simp [show b+1≠a by omega]
  have hc : c+1 ∉ ({a,b,c} : Finset ℕ) := by simp [show c+1≠a by omega,show c+1≠b by omega]
  rw [adjacentGaps,Finset.card_filter,Finset.sum_insert (by simp [hab.ne,(hab.trans hbc).ne]),
    Finset.sum_insert (by simpa using hbc.ne),Finset.sum_singleton,ite_eq_right hc]
  simp [ha,hb]

end SpatialMomentNormals
