import SpatialCellEncoding

namespace SpatialMomentNormals

open scoped BigOperators

def sampleGaps (m : ℕ) : Finset ℕ := Finset.Ico 1 m

def outerGapPair (m : ℕ) : Finset ℕ := {1,m-1}

def allGapPairs (m : ℕ) : Finset (Finset ℕ) := (sampleGaps m).powersetCard 2

def allGapTriples (m : ℕ) : Finset (Finset ℕ) := (sampleGaps m).powersetCard 3

def cellCodes (m : ℕ) : Finset (Finset ℕ) :=
  insert ∅ (((allGapPairs m).erase (outerGapPair m)) ∪ allGapTriples m)

theorem ordered_pair_eq {a b a' b' : ℕ} (hab : a<b) (hab' : a'<b')
    (he : ({a,b} : Finset ℕ) = {a',b'}) : a=a' ∧ b=b' := by
  have ha : a∈({a',b'} : Finset ℕ) := by rw [← he]; simp
  have hb : b∈({a',b'} : Finset ℕ) := by rw [← he]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  omega

theorem ordered_triple_eq {a b c a' b' c' : ℕ} (hab : a<b) (hbc : b<c)
    (hab' : a'<b') (hbc' : b'<c') (he : ({a,b,c} : Finset ℕ) = {a',b',c'}) :
    a=a' ∧ b=b' ∧ c=c' := by
  have ha : a ∈ ({a',b',c'} : Finset ℕ) := by rw [← he]; simp
  have hb : b ∈ ({a',b',c'} : Finset ℕ) := by rw [← he]; simp
  have hc : c ∈ ({a',b',c'} : Finset ℕ) := by rw [← he]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc
  omega

theorem card_pair_of_lt {a b : ℕ} (h : a<b) : ({a,b} : Finset ℕ).card = 2 :=
  Finset.card_eq_two.mpr ⟨a,b,h.ne,rfl⟩

theorem card_triple_of_lt {a b c : ℕ} (hab : a<b) (hbc : b<c) :
    ({a,b,c} : Finset ℕ).card = 3 :=
  Finset.card_eq_three.mpr ⟨a,b,c,hab.ne,(hab.trans hbc).ne,hbc.ne,rfl⟩

theorem gapPair_mem_iff {m a b : ℕ} (hab : a<b) :
    ({a,b} : Finset ℕ) ∈ allGapPairs m ↔ 1≤a ∧ b<m := by
  simp only [allGapPairs,Finset.mem_powersetCard,card_pair_of_lt hab,and_true]
  constructor
  · intro h
    have ha := h (show a∈({a,b} : Finset ℕ) by simp)
    have hb := h (show b∈({a,b} : Finset ℕ) by simp)
    simp only [sampleGaps,Finset.mem_Ico] at ha hb
    omega
  · rintro ⟨ha,hb⟩ k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    simp only [sampleGaps,Finset.mem_Ico]
    omega

theorem gapTriple_mem_iff {m a b c : ℕ} (hab : a<b) (hbc : b<c) :
    ({a,b,c} : Finset ℕ) ∈ allGapTriples m ↔ 1≤a ∧ c<m := by
  simp only [allGapTriples,Finset.mem_powersetCard,card_triple_of_lt hab hbc,and_true]
  constructor
  · intro h
    have ha := h (show a∈({a,b,c} : Finset ℕ) by simp)
    have hc := h (show c∈({a,b,c} : Finset ℕ) by simp)
    simp only [sampleGaps,Finset.mem_Ico] at ha hc
    omega
  · rintro ⟨ha,hc⟩ k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    simp only [sampleGaps,Finset.mem_Ico]
    omega

theorem sorted_gapPair {m : ℕ} {T : Finset ℕ} (hT : T ∈ allGapPairs m) :
    ∃ a b : ℕ, 1≤a ∧ a<b ∧ b<m ∧ T={a,b} := by
  have hC := (Finset.mem_powersetCard.mp hT).2
  obtain ⟨a,b,hne,he⟩ := Finset.card_eq_two.mp hC
  rcases lt_or_gt_of_ne hne with hab | hba
  · have ⟨ha,hb⟩ := (gapPair_mem_iff hab).mp (he ▸ hT)
    exact ⟨a,b,ha,hab,hb,he⟩
  · have he' : T={b,a} := he.trans (Finset.pair_comm _ _)
    have ⟨hb,ha⟩ := (gapPair_mem_iff hba).mp (he' ▸ hT)
    exact ⟨b,a,hb,hba,ha,he'⟩

theorem sorted_gapTriple {m : ℕ} {T : Finset ℕ} (hT : T ∈ allGapTriples m) :
    ∃ a b c : ℕ, 1≤a ∧ a<b ∧ b<c ∧ c<m ∧ T={a,b,c} := by
  classical
  have hC := (Finset.mem_powersetCard.mp hT).2
  let e := T.orderEmbOfFin hC
  have hEq : T = {e 0,e 1,e 2} := by
    rw [← Finset.image_orderEmbOfFin_univ T hC]
    change Finset.image e Finset.univ = _
    rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp
  have hab : e 0 < e 1 := e.strictMono (by decide)
  have hbc : e 1 < e 2 := e.strictMono (by decide)
  have ⟨ha,hc⟩ := (gapTriple_mem_iff hab hbc).mp (hEq ▸ hT)
  exact ⟨e 0,e 1,e 2,ha,hab,hbc,hc,hEq⟩

theorem outerGapPair_mem {m : ℕ} (hm : 4≤m) :
    outerGapPair m ∈ allGapPairs m := by
  exact (gapPair_mem_iff (show 1<m-1 by omega)).mpr (by omega)

private theorem gapPair_ne_outer_iff {m a b : ℕ} (hm : 4≤m) (hab : a<b) :
    ({a,b} : Finset ℕ) ≠ outerGapPair m ↔ a≠1 ∨ b+1≠m := by
  constructor
  · intro h
    by_contra! he
    apply h
    have hb : b=m-1 := by omega
    rw [outerGapPair,he.1,hb]
  · intro h he
    have ⟨ha,hb⟩ := ordered_pair_eq hab (show 1<m-1 by omega) he
    omega

theorem all_codes {m : ℕ} (hm : 4≤m) :
    (cells605 (arrangementForms m) (arrangementOffsets m)).image (sampleToggles m) = cellCodes m := by
  classical
  ext T
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s,hS,rfl⟩
    rcases (classify_bounded_cells hm).mp hS with rfl | ⟨a,b,ha,hab,hb,hSafe,rfl⟩ |
      ⟨a,b,c,ha,hab,hbc,hc,rfl⟩
    · rw [toggles_shellSigns]
      exact Finset.mem_insert_self _ _
    · rw [toggles_twoGapSigns ha hab hb]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.mpr
        ⟨(gapPair_ne_outer_iff hm hab).mpr hSafe,(gapPair_mem_iff hab).mpr ⟨ha,hb⟩⟩))
    · rw [toggles_threeGapSigns ha hab hbc hc]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ((gapTriple_mem_iff hab hbc).mpr ⟨ha,hc⟩))
  · intro hT
    rcases Finset.mem_insert.mp hT with rfl | h
    · exact ⟨shellSigns m,shellSigns_cell hm,toggles_shellSigns m⟩
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨a,b,ha,hab,hb,rfl⟩ := sorted_gapPair (Finset.mem_erase.mp h).2
        have hSafe := (gapPair_ne_outer_iff hm hab).mp (Finset.mem_erase.mp h).1
        exact ⟨twoGapSigns m a b,two_gap_cell ha hab hb hSafe,toggles_twoGapSigns ha hab hb⟩
      · obtain ⟨a,b,c,ha,hab,hbc,hc,rfl⟩ := sorted_gapTriple h
        exact ⟨threeGapSigns m a b c,threeGapSigns_cell ha hab hbc hc,toggles_threeGapSigns ha hab hbc hc⟩

theorem cell_codes_inj {m : ℕ} (hm : 4≤m) :
    Set.InjOn (sampleToggles m)
      (↑(cells605 (arrangementForms m) (arrangementOffsets m)) : Set (Fin (m+1) → Bool)) := by
  intro s hs t ht he
  rcases (classify_bounded_cells hm).mp hs with rfl | ⟨a,b,ha,hab,hb,hSafe,rfl⟩ |
    ⟨a,b,c,ha,hab,hbc,hc,rfl⟩ <;>
    rcases (classify_bounded_cells hm).mp ht with rfl | ⟨a',b',ha',hab',hb',hSafe',rfl⟩ |
      ⟨a',b',c',ha',hab',hbc',hc',rfl⟩
  all_goals try rfl
  all_goals
    simp (disch := omega) only [toggles_shellSigns,toggles_twoGapSigns,toggles_threeGapSigns] at he
  all_goals try
    have hcEq := congrArg Finset.card he
    simp (disch := omega) only [Finset.card_empty,card_pair_of_lt,card_triple_of_lt] at hcEq
    omega
  · obtain ⟨rfl,rfl⟩ := ordered_pair_eq hab hab' he
    rfl
  · obtain ⟨rfl,rfl,rfl⟩ := ordered_triple_eq hab hbc hab' hbc' he
    rfl

/-- The constructed arrangement has exactly the usual binomial number
of bounded chambers, obtained here directly from its sign vectors. -/
theorem card_cells_constructed {m : ℕ} (hm : 4≤m) :
    (cells605 (arrangementForms m) (arrangementOffsets m)).card = m.choose 3 := by
  classical
  rw [← Finset.card_image_of_injOn (cell_codes_inj hm),all_codes hm]
  have hSep : Disjoint ((allGapPairs m).erase (outerGapPair m)) (allGapTriples m) := by
    rw [Finset.disjoint_left]
    intro T h₂ h₃
    have he₂ := (Finset.mem_powersetCard.mp (Finset.mem_erase.mp h₂).2).2
    have he₃ := (Finset.mem_powersetCard.mp h₃).2
    omega
  have hNone : (∅ : Finset ℕ) ∉ (allGapPairs m).erase (outerGapPair m) ∪ allGapTriples m := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · have hc := (Finset.mem_powersetCard.mp (Finset.mem_erase.mp h).2).2
      simp at hc
    · have hc := (Finset.mem_powersetCard.mp h).2
      simp at hc
  have hCard : (sampleGaps m).card = m-1 := by simp [sampleGaps]
  rw [cellCodes,Finset.card_insert_of_notMem hNone,Finset.card_union_of_disjoint hSep,
    Finset.card_erase_of_mem (outerGapPair_mem hm),allGapPairs,allGapTriples,
    Finset.card_powersetCard,Finset.card_powersetCard,hCard]
  have hPos : 1 ≤ (m-1).choose 2 := Nat.choose_pos (by omega)
  have hM : m-1+1=m := by omega
  calc
    _ = (m-1+1).choose 3 := by
      rw [Nat.choose_succ_succ]
      change ((m-1).choose 2-1+(m-1).choose 3)+1 =
        (m-1).choose 2+(m-1).choose 3
      omega
    _ = m.choose 3 := by rw [hM]

end SpatialMomentNormals
