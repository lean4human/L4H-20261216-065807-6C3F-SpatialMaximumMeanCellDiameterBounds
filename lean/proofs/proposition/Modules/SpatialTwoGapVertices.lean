import SpatialTwoGapSigns
import SpatialShellGraph

namespace SpatialMomentNormals

open ArrangementIncidence

theorem old_coords_of_labels {m : ℕ} {p : Coefficients}
    (hCard : (activeLabels m p).card = 3) (hCut : cutValue m p ≠ 1) :
    ∃ A B C : ℕ, 1 ≤ A ∧ A < B ∧ B < C ∧ C ≤ m ∧ p = triplePoint A B C := by
  let t := (activeLabels m p).orderEmbOfFin hCard
  have hMem (i : Fin 3) : t i ∈ activeLabels m p := Finset.orderEmbOfFin_mem _ _ _
  have hBounds (i : Fin 3) : 1 ≤ t i ∧ t i ≤ m := by
    have h := activeLabels_bounds (hMem i)
    have hNe : t i ≠ m+1 := fun he => hCut (mem_activeLabels_cut.mp (he ▸ hMem i))
    omega
  have hRoot (i : Fin 3) : (t i : ℝ)^3 + eval (t i) p = 0 := by
    have h := (mem_activeLabels_sample (hBounds i).1 (hBounds i).2).mp (hMem i)
    linarith
  have hAB : t 0 < t 1 := t.strictMono (by decide)
  have hBC : t 1 < t 2 := t.strictMono (by decide)
  exact ⟨t 0,t 1,t 2,(hBounds 0).1,hAB,hBC,(hBounds 2).2,
    eq_triplePoint_of_roots (by exact_mod_cast hAB) (by exact_mod_cast hBC) (hRoot 0) (hRoot 1) (hRoot 2)⟩

private theorem cut_coords_of_labels {m : ℕ} {p : Coefficients}
    (hCard : (activeLabels m p).card = 3) (hCut : cutValue m p = 1) :
    ∃ A B : ℕ, 1 ≤ A ∧ A < B ∧ B ≤ m ∧
      eval A p = -(A : ℝ)^3 ∧ eval B p = -(B : ℝ)^3 := by
  let S := (activeLabels m p).erase (m+1)
  have hTwo : S.card = 2 := by
    change ((activeLabels m p).erase (m+1)).card = 2
    rw [Finset.card_erase_of_mem (mem_activeLabels_cut.mpr hCut),hCard]
  let t := S.orderEmbOfFin hTwo
  have hMem (i : Fin 2) : t i ∈ (activeLabels m p).erase (m+1) := Finset.orderEmbOfFin_mem _ _ _
  have hBounds (i : Fin 2) : 1 ≤ t i ∧ t i ≤ m := by
    have ⟨hne,hmem⟩ := Finset.mem_erase.mp (hMem i)
    have h := activeLabels_bounds hmem
    omega
  have hRoot (i : Fin 2) : eval (t i) p = -(t i : ℝ)^3 :=
    (mem_activeLabels_sample (hBounds i).1 (hBounds i).2).mp (Finset.mem_erase.mp (hMem i)).2
  exact ⟨t 0,t 1,(hBounds 0).1,t.strictMono (by decide),(hBounds 1).2,hRoot 0,hRoot 1⟩

private theorem cut_sample_zero_from_labels {m A B : ℕ} {p : Coefficients}
    (hLabel : activeLabels m p = {A,B,m+1}) :
    ∀ k : ℕ, 1 ≤ k → k ≤ m → (eval k p = -(k : ℝ)^3 ↔ k = A ∨ k = B) := by
  intro k hLo hHi
  rw [← mem_activeLabels_sample hLo hHi,hLabel]
  simp [show k ≠ m+1 by omega]

def twoGapLabels (m A B : ℕ) (onCut : Bool) : Finset ℕ :=
  if onCut then {A,B,m+1} else {1,A,B}

theorem labels_of_twoGap_vertex {m a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b < m)
    (hSafe : a ≠ 1 ∨ b+1 ≠ m) {p : Coefficients}
    (hp : vertex605 (region605 (arrangementForms m) (arrangementOffsets m) (twoGapSigns m a b)) p) :
    ∃ A B : ℕ, ∃ onCut : Bool, (A = a ∨ A = a+1) ∧ (B = b ∨ B = b+1) ∧
      A < B ∧ (onCut = true ∨ 1 < A) ∧ activeLabels m p = twoGapLabels m A B onCut := by
  have hCard := ((vertex_iff_card_activePlanes (arrangement_simple m) (twoGapSigns m a b) p).mp hp).2
  have hLabelCard : (activeLabels m p).card = 3 := by simpa only [activeLabels,Finset.card_map] using hCard
  have hFits := ((mem_twoGapRegion_iff p).mp hp.1).2
  by_cases hCut : cutValue m p = 1
  · obtain ⟨A,B,hA,hAB,hB,hLeft,hRight⟩ := cut_coords_of_labels hLabelCard hCut
    have hLabels := activeLabels_at_cut_pair hA hAB hB hCut hLeft hRight
    have hShape := (twoGap_cut_point_iff ha hab hb hSafe hA hAB hB hCut hLeft hRight
      (cut_sample_zero_from_labels hLabels)).mp hFits
    exact ⟨A,B,true,hShape.1,hShape.2,hAB,Or.inl rfl,by simpa [twoGapLabels] using hLabels⟩
  · obtain ⟨A,B,C,hA,hAB,hBC,hC,hP⟩ := old_coords_of_labels hLabelCard hCut
    rw [hP] at hFits
    obtain ⟨rfl,hLeft,hRight⟩ := (twoGap_old_point_iff ha hab hb hA hAB hBC hC).mp hFits
    refine ⟨B,C,false,hLeft,hRight,hBC,Or.inr hAB,?_⟩
    rw [hP]
    simp only [twoGapLabels,Bool.false_eq_true,ite_false]
    apply activeLabels_eq_of_three
    · exact Finset.card_eq_three.mpr ⟨1,B,C,by omega,by omega,by omega,rfl⟩
    · intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      exact (mem_activeLabels_sample (by omega) (by omega)).mpr ((sample_root_iff 1 B C k).mpr hk)

theorem exists_twoGap_vertex_with_labels {m a b A B : ℕ} {onCut : Bool}
    (ha : 1 ≤ a) (hab : a < b) (hb : b < m) (hSafe : a ≠ 1 ∨ b+1 ≠ m)
    (hLeft : A = a ∨ A = a+1) (hRight : B = b ∨ B = b+1)
    (hAB : A < B) (hOn : onCut = true ∨ 1 < A) :
    ∃ p, vertex605 (region605 (arrangementForms m) (arrangementOffsets m) (twoGapSigns m a b)) p ∧
      activeLabels m p = twoGapLabels m A B onCut := by
  have hA : 1 ≤ A := by omega
  have hB : B ≤ m := by omega
  have vertex_of_labels (p : Coefficients)
      (hP : p ∈ region605 (arrangementForms m) (arrangementOffsets m) (twoGapSigns m a b))
      (hCard : (activeLabels m p).card = 3) :
      vertex605 (region605 (arrangementForms m) (arrangementOffsets m) (twoGapSigns m a b)) p := by
    apply (vertex_iff_card_activePlanes (arrangement_simple m) (twoGapSigns m a b) p).mpr
    exact ⟨hP,by simpa only [activeLabels,Finset.card_map] using hCard⟩
  cases onCut
  · have hOne : 1 < A := by simpa using hOn
    let p := triplePoint (1 : ℝ) (A : ℝ) (B : ℝ)
    have hFit := (twoGap_old_point_iff ha hab hb (show 1 ≤ (1 : ℕ) by omega) hOne hAB hB).mpr
      ⟨rfl,hLeft,hRight⟩
    have hNeg : cutValue m p < 0 := cutValue_triplePoint_lt_zero
      ⟨le_rfl,by exact_mod_cast (show 1 ≤ m by omega)⟩
      ⟨by exact_mod_cast hA,by exact_mod_cast (show A ≤ m by omega)⟩
      ⟨by exact_mod_cast (show 1 ≤ B by omega),by exact_mod_cast hB⟩
    have hP : p ∈ region605 (arrangementForms m) (arrangementOffsets m) (twoGapSigns m a b) :=
      (mem_twoGapRegion_iff p).mpr ⟨hNeg.le.trans (by norm_num),by simpa only [p,Nat.cast_one] using hFit⟩
    have hT : ({1,A,B} : Finset ℕ).card = 3 :=
      Finset.card_eq_three.mpr ⟨1,A,B,by omega,by omega,by omega,rfl⟩
    have hLabels : activeLabels m p = {1,A,B} := by
      apply activeLabels_eq_of_three hT
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      apply (mem_activeLabels_sample (by omega) (by omega)).mpr
      simpa only [p,Nat.cast_one] using (sample_root_iff 1 A B k).mpr hk
    exact ⟨p,vertex_of_labels p hP (hLabels ▸ hT),by simpa [twoGapLabels] using hLabels⟩
  · obtain ⟨p,hCut,hEqA,hEqB,_⟩ := cut_vertex_negative_iff hA hAB hB
    have hLabels := activeLabels_at_cut_pair hA hAB hB hCut hEqA hEqB
    have hFit := (twoGap_cut_point_iff ha hab hb hSafe hA hAB hB hCut hEqA hEqB
      (cut_sample_zero_from_labels hLabels)).mpr ⟨hLeft,hRight⟩
    have hP := (mem_twoGapRegion_iff p).mpr ⟨hCut.le,hFit⟩
    have hT : ({A,B,m+1} : Finset ℕ).card = 3 :=
      Finset.card_eq_three.mpr ⟨A,B,m+1,by omega,by omega,by omega,rfl⟩
    exact ⟨p,vertex_of_labels p hP (hLabels ▸ hT),by simpa [twoGapLabels] using hLabels⟩

end SpatialMomentNormals
