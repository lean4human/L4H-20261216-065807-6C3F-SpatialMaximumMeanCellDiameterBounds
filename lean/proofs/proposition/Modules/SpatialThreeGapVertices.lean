import SpatialThreeGapCells
import SpatialClosedGaps
import ArrangementEdges

namespace SpatialMomentNormals

theorem three_gap_region_roots {m a b c : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (hc : c < m) {s : Fin (m+1) → Bool}
    (hS : ∀ i : Fin m, s i.castSucc = decide
      (sampleIndex i ≤ a ∨ b < sampleIndex i ∧ sampleIndex i ≤ c))
    (hCell : s ∈ cells605 (arrangementForms m) (arrangementOffsets m))
    {x : Coefficients} (hx : x ∈ region605 (arrangementForms m) (arrangementOffsets m) s) :
    ∃ A ∈ Set.Icc (a : ℝ) ((a : ℝ)+1),
      ∃ B ∈ Set.Icc (b : ℝ) ((b : ℝ)+1),
      ∃ C ∈ Set.Icc (c : ℝ) ((c : ℝ)+1), x = triplePoint A B C := by
  have hStrict := hCell
  simp only [cells605,Finset.mem_filter,Finset.mem_univ,true_and] at hStrict
  obtain ⟨p,hp⟩ := hStrict.1
  let gap : Fin 3 → ℕ := ![a,b,c]
  have hInterior (i : Fin 3) : 1 ≤ gap i ∧ gap i < m := by
    fin_cases i <;> simp [gap] <;> omega
  let l (i : Fin 3) : Fin m := ⟨gap i-1,by have := hInterior i; omega⟩
  let r (i : Fin 3) : Fin m := ⟨gap i,(hInterior i).2⟩
  have hL (i : Fin 3) : sampleIndex (l i) = gap i := by
    change gap i-1+1 = gap i
    have := (hInterior i).1
    omega
  have hR (i : Fin 3) : sampleIndex (r i) = gap i+1 := rfl
  have hSignL (i : Fin 3) : s (l i).castSucc = decide (i ≠ 1) := by
    rw [hS,hL]
    fin_cases i <;> simp [gap] <;> omega
  have hSignR (i : Fin 3) : s (r i).castSucc = decide (i = 1) := by
    rw [hS,hR]
    fin_cases i <;> simp [gap] <;> omega
  have hWeak (i : Fin 3) :
      gapOrientation i * cubicValue x (gap i) ≤ 0 ∧
        0 ≤ gapOrientation i * cubicValue x ((gap i : ℝ)+1) := by
    have hl := show if s (l i).castSucc then
        arrangementForms m (l i).castSucc x ≤ arrangementOffsets m (l i).castSucc
      else arrangementOffsets m (l i).castSucc ≤ arrangementForms m (l i).castSucc x from hx _
    have hr := show if s (r i).castSucc then
        arrangementForms m (r i).castSucc x ≤ arrangementOffsets m (r i).castSucc
      else arrangementOffsets m (r i).castSucc ≤ arrangementForms m (r i).castSucc x from hx _
    simp only [hSignL,hSignR,arrangementForms_old,arrangementOffsets_old,hL,hR,Nat.cast_add,Nat.cast_one] at hl hr
    by_cases hi : i = 1 <;> simp [hi,gapOrientation,cubicValue] at hl hr ⊢ <;> constructor <;> linarith
  have hSound (i : Fin 3) :
      gapOrientation i * cubicValue p (gap i) < 0 ∧
        0 < gapOrientation i * cubicValue p ((gap i : ℝ)+1) := by
    have hl := hp (l i).castSucc
    have hr := hp (r i).castSucc
    simp only [hSignL,hSignR,arrangementForms_old,arrangementOffsets_old,hL,hR,Nat.cast_add,Nat.cast_one] at hl hr
    by_cases hi : i = 1 <;> simp [hi,gapOrientation,cubicValue] at hl hr ⊢ <;> constructor <;> linarith
  have hAB : (a : ℝ)+1 ≤ b := by exact_mod_cast hab
  have hBC : (b : ℝ)+1 ≤ c := by exact_mod_cast hbc
  simpa [gap] using roots_mem_closed_gaps x p (fun i => (gap i : ℝ))
    (fun i => (gap i : ℝ)+1) (fun _ => by linarith) hAB hBC hWeak hSound

theorem three_gap_region_cut_inactive {m a b c : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (hc : c < m) {s : Fin (m+1) → Bool}
    (hS : ∀ i : Fin m, s i.castSucc = decide
      (sampleIndex i ≤ a ∨ b < sampleIndex i ∧ sampleIndex i ≤ c))
    (hCell : s ∈ cells605 (arrangementForms m) (arrangementOffsets m))
    {x : Coefficients} (hx : x ∈ region605 (arrangementForms m) (arrangementOffsets m) s) :
    cutValue m x < 0 := by
  obtain ⟨A,hA,B,hB,C,hC,rfl⟩ := three_gap_region_roots ha hab hbc hc hS hCell hx
  have h₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h₂ : (a : ℝ)+1 ≤ b := by exact_mod_cast hab
  have h₃ : (b : ℝ)+1 ≤ c := by exact_mod_cast hbc
  have h₄ : (c : ℝ)+1 ≤ m := by exact_mod_cast hc
  exact cutValue_triplePoint_lt_zero ⟨by linarith [hA.1],by linarith [hA.2]⟩
    ⟨by linarith [hB.1],by linarith [hB.2]⟩ ⟨by linarith [hC.1],by linarith [hC.2]⟩

/-- Each vertex of the three-gap chamber chooses one endpoint of each
gap. The three chosen endpoints are distinct. -/
theorem three_gap_vertex_endpoints {m a b c : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (hc : c < m) {s : Fin (m+1) → Bool}
    (hS : ∀ i : Fin m, s i.castSucc = decide
      (sampleIndex i ≤ a ∨ b < sampleIndex i ∧ sampleIndex i ≤ c))
    (hCell : s ∈ cells605 (arrangementForms m) (arrangementOffsets m))
    {x : Coefficients} (hx : vertex605 (region605 (arrangementForms m) (arrangementOffsets m) s) x) :
    ∃ a' b' c' : ℕ, (a' = a ∨ a' = a+1) ∧ (b' = b ∨ b' = b+1) ∧
      (c' = c ∨ c' = c+1) ∧ a' < b' ∧ b' < c' ∧ x = triplePoint a' b' c' := by
  open ArrangementIncidence in
  have hCard : (activePlanes (arrangementForms m) (arrangementOffsets m) x).card = 3 :=
    ((vertex_iff_card_activePlanes (arrangement_simple m) s x).mp hx).2
  have hCut := three_gap_region_cut_inactive ha hab hbc hc hS hCell hx.1
  have hNot : Fin.last m ∉ ArrangementIncidence.activePlanes
      (arrangementForms m) (arrangementOffsets m) x := by
    simp
    linarith
  obtain ⟨A,hA,B,hB,C,hC,hX⟩ := three_gap_region_roots ha hab hbc hc hS hCell hx.1
  obtain ⟨i,j,k,hij,hik,hjk,hOld⟩ := three_old hCard hNot
  have sample_root (l : Fin m)
      (hl : l.castSucc ∈ ({i.castSucc,j.castSucc,k.castSucc} : Finset (Fin (m+1)))) :
      (sampleIndex l : ℝ) = A ∨ (sampleIndex l : ℝ) = B ∨ (sampleIndex l : ℝ) = C := by
    have he : eval (sampleIndex l) x = -(sampleIndex l : ℝ)^3 := by
      have h := (ArrangementIncidence.mem_activePlanes (arrangementForms m)
        (arrangementOffsets m) x l.castSucc).mp (hOld ▸ hl)
      simpa using h
    have hFactor := eval_triplePoint A B C (sampleIndex l)
    rw [← hX,he,add_neg_cancel] at hFactor
    simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using hFactor.symm
  have sample_ne (l l' : Fin m) (h : l ≠ l') : (sampleIndex l : ℝ) ≠ sampleIndex l' := by
    intro he
    exact h (sampleIndex_injective (by exact_mod_cast he))
  have hi := sample_root i (by simp)
  have hj := sample_root j (by simp)
  have hk := sample_root k (by simp)
  have hIJ := sample_ne i j hij
  have hIK := sample_ne i k hik
  have hJK := sample_ne j k hjk
  have hABC : A ≠ B ∧ A ≠ C ∧ B ≠ C := by grind
  have hAll : (∃ l : Fin m, (sampleIndex l : ℝ) = A) ∧
      (∃ l : Fin m, (sampleIndex l : ℝ) = B) ∧ (∃ l : Fin m, (sampleIndex l : ℝ) = C) := by
    refine ⟨?_,?_,?_⟩
    all_goals
      by_contra! hMissing
      have hMissI := hMissing i
      have hMissJ := hMissing j
      have hMissK := hMissing k
      grind
  obtain ⟨⟨iA,hIA⟩,⟨iB,hIB⟩,⟨iC,hIC⟩⟩ := hAll
  have hAB : (a : ℝ)+1 ≤ b := by exact_mod_cast hab
  have hBC : (b : ℝ)+1 ≤ c := by exact_mod_cast hbc
  have hLessAB : A < B := lt_of_le_of_ne (hA.2.trans (hAB.trans hB.1)) hABC.1
  have hLessBC : B < C := lt_of_le_of_ne (hB.2.trans (hBC.trans hC.1)) hABC.2.2
  have endpoint (l : Fin m) (v : ℕ) (h : (sampleIndex l : ℝ) ∈ Set.Icc (v : ℝ) ((v : ℝ)+1)) :
      sampleIndex l = v ∨ sampleIndex l = v+1 := by
    have hL : v ≤ sampleIndex l := by exact_mod_cast h.1
    have hR : sampleIndex l ≤ v+1 := by exact_mod_cast h.2
    omega
  refine ⟨sampleIndex iA,sampleIndex iB,sampleIndex iC,
    endpoint iA a (by simpa only [hIA] using hA),
    endpoint iB b (by simpa only [hIB] using hB),
    endpoint iC c (by simpa only [hIC] using hC),?_,?_,?_⟩
  · rw [← hIA,← hIB] at hLessAB
    exact_mod_cast hLessAB
  · rw [← hIB,← hIC] at hLessBC
    exact_mod_cast hLessBC
  · simpa only [hIA,hIB,hIC] using hX

/-- Every choice of distinct gap endpoints yields a vertex of the chamber. -/
theorem three_gap_endpoint_vertex {m a b c A B C : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (hc : c < m) {s : Fin (m+1) → Bool}
    (hCutSign : s (Fin.last m) = true)
    (hS : ∀ i : Fin m, s i.castSucc = decide
      (sampleIndex i ≤ a ∨ b < sampleIndex i ∧ sampleIndex i ≤ c))
    (hA : A = a ∨ A = a+1) (hB : B = b ∨ B = b+1) (hC : C = c ∨ C = c+1)
    (hAB : A < B) (hBC : B < C) :
    vertex605 (region605 (arrangementForms m) (arrangementOffsets m) s) (triplePoint A B C) := by
  classical
  let x := triplePoint (A : ℝ) (B : ℝ) (C : ℝ)
  let T := ArrangementIncidence.activePlanes (arrangementForms m) (arrangementOffsets m) x
  have ha' : (1 : ℝ) ≤ A ∧ (A : ℝ) ≤ m :=
    ⟨by exact_mod_cast (show 1 ≤ A by omega),by exact_mod_cast (show A ≤ m by omega)⟩
  have hb' : (1 : ℝ) ≤ B ∧ (B : ℝ) ≤ m :=
    ⟨by exact_mod_cast (show 1 ≤ B by omega),by exact_mod_cast (show B ≤ m by omega)⟩
  have hc' : (1 : ℝ) ≤ C ∧ (C : ℝ) ≤ m :=
    ⟨by exact_mod_cast (show 1 ≤ C by omega),by exact_mod_cast (show C ≤ m by omega)⟩
  have hAB' : (A : ℝ) < B := by exact_mod_cast hAB
  have hBC' : (B : ℝ) < C := by exact_mod_cast hBC
  have eq_at_root (k : ℕ) (hk : k = A ∨ k = B ∨ k = C) :
      eval k x = -(k : ℝ)^3 := by
    have hFactor := eval_triplePoint A B C k
    rcases hk with rfl | rfl | rfl <;>
      simp only [sub_self,mul_zero,zero_mul] at hFactor <;> linarith
  have fit_at_sample (k : ℕ) :
      if decide (k ≤ a ∨ b < k ∧ k ≤ c) then eval k x ≤ -(k : ℝ)^3
      else -(k : ℝ)^3 ≤ eval k x := by
    have hSign := old_vertex_negative_iff (x := (k : ℝ)) hAB' hBC'
    have hSignNat : eval k x < -(k : ℝ)^3 ↔ k < A ∨ B < k ∧ k < C := by
      rw [show eval k x < -(k : ℝ)^3 ↔ _ from hSign]
      norm_cast
    by_cases hk : k ≤ a ∨ b < k ∧ k ≤ c
    · simp only [hk,decide_true,ite_true]
      by_cases hEq : k = A ∨ k = B ∨ k = C
      · exact (eq_at_root k hEq).le
      · exact (hSignNat.mpr (by omega)).le
    · simp only [hk,decide_false,Bool.false_eq_true,ite_false]
      apply le_of_not_gt
      intro hNeg
      have := hSignNat.mp hNeg
      omega
  have hMem : x ∈ region605 (arrangementForms m) (arrangementOffsets m) s := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · simpa only [hS,arrangementForms_old,arrangementOffsets_old] using fit_at_sample (sampleIndex j)
    · simpa only [hCutSign,arrangementForms_cut,arrangementOffsets_cut,ite_true]
        using (cutValue_triplePoint_lt_zero ha' hb' hc').le.trans (by norm_num : (0 : ℝ) ≤ 1)
  have idx (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ m) :
      ∃ i : Fin m, sampleIndex i = k := by
    refine ⟨⟨k-1,by omega⟩,?_⟩
    change k-1+1 = k
    omega
  obtain ⟨iA,hIA⟩ := idx A (by omega) (by omega)
  obtain ⟨iB,hIB⟩ := idx B (by omega) (by omega)
  obtain ⟨iC,hIC⟩ := idx C (by omega) (by omega)
  have hIAneB : iA.castSucc ≠ iB.castSucc := by
    intro he
    have hIndex := congrArg sampleIndex (Fin.castSucc_injective m he)
    omega
  have hIAneC : iA.castSucc ≠ iC.castSucc := by
    intro he
    have hIndex := congrArg sampleIndex (Fin.castSucc_injective m he)
    omega
  have hIBneC : iB.castSucc ≠ iC.castSucc := by
    intro he
    have hIndex := congrArg sampleIndex (Fin.castSucc_injective m he)
    omega
  have hCard₀ : ({iA.castSucc,iB.castSucc,iC.castSucc} : Finset (Fin (m+1))).card = 3 :=
    Finset.card_eq_three.mpr ⟨_,_,_,hIAneB,hIAneC,hIBneC,rfl⟩
  have hActive (i : Fin m) (h : sampleIndex i = A ∨ sampleIndex i = B ∨ sampleIndex i = C) :
      i.castSucc ∈ T := by
    simpa [T] using eq_at_root (sampleIndex i) h
  have hSubset : ({iA.castSucc,iB.castSucc,iC.castSucc} : Finset (Fin (m+1))) ⊆ T := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact hActive _ (Or.inl hIA)
    · exact hActive _ (Or.inr (Or.inl hIB))
    · exact hActive _ (Or.inr (Or.inr hIC))
  have hCard : T.card = 3 := le_antisymm
    (ArrangementIncidence.card_activePlanes_le (arrangement_simple m) x)
    (hCard₀ ▸ Finset.card_le_card hSubset)
  exact (ArrangementIncidence.vertex_iff_card_activePlanes (arrangement_simple m) s x).mpr ⟨hMem,hCard⟩

end SpatialMomentNormals
