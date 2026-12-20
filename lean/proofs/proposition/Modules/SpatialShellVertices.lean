import SpatialShellSigns
import SpatialThreeGapEdges
import Mathlib.Data.Finset.Sort

namespace SpatialMomentNormals

open ArrangementIncidence

noncomputable def activeLabels (m : ℕ) (p : Coefficients) : Finset ℕ :=
  (activePlanes (arrangementForms m) (arrangementOffsets m) p).map (labelPlane m)

theorem mem_activeLabels_sample {m k : ℕ} {p : Coefficients} (hLo : 1 ≤ k) (hHi : k ≤ m) :
    k ∈ activeLabels m p ↔ eval k p = -(k : ℝ)^3 := by
  let i : Fin m := ⟨k-1,by omega⟩
  have hIndex : sampleIndex i = k := by change k-1+1=k; omega
  have hLabel : labelPlane m i.castSucc = k := hIndex
  rw [← hLabel,activeLabels,Finset.mem_map',mem_activePlanes,arrangementForms_old,arrangementOffsets_old,hIndex,hLabel]

theorem mem_activeLabels_cut {m : ℕ} {p : Coefficients} :
    m+1 ∈ activeLabels m p ↔ cutValue m p = 1 := by
  have hLabel : labelPlane m (Fin.last m) = m+1 := rfl
  rw [← hLabel,activeLabels,Finset.mem_map',mem_activePlanes,arrangementForms_cut,arrangementOffsets_cut]

theorem activeLabels_bounds {m : ℕ} {p : Coefficients} {k : ℕ} (hk : k ∈ activeLabels m p) :
    1 ≤ k ∧ k ≤ m+1 := by
  unfold activeLabels at hk
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hk
  change 1 ≤ i.val+1 ∧ i.val+1 ≤ m+1
  exact ⟨Nat.succ_pos _,i.isLt⟩

theorem mem_shell_region_iff {m : ℕ} {s : Fin (m+1) → Bool} (hCut : s (Fin.last m) = true)
    (hS : ∀ i : Fin m, s i.castSucc = false) (p : Coefficients) :
    p ∈ region605 (arrangementForms m) (arrangementOffsets m) s ↔
      cutValue m p ≤ 1 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ m → -(k : ℝ)^3 ≤ eval k p := by
  constructor
  · intro hp
    refine ⟨?_,?_⟩
    · have h := show if s (Fin.last m) then
          arrangementForms m (Fin.last m) p ≤ arrangementOffsets m (Fin.last m)
        else arrangementOffsets m (Fin.last m) ≤ arrangementForms m (Fin.last m) p from hp _
      simpa [hCut] using h
    · intro k hLo hHi
      let i : Fin m := ⟨k-1,by omega⟩
      have hIndex : sampleIndex i = k := by change k-1+1=k; omega
      have hpI := show if s i.castSucc then
          arrangementForms m i.castSucc p ≤ arrangementOffsets m i.castSucc
        else arrangementOffsets m i.castSucc ≤ arrangementForms m i.castSucc p from hp _
      simpa [hS,hIndex] using hpI
  · rintro ⟨hQ,hAll⟩ i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · have h := hAll (sampleIndex j) (sampleIndex_bounds j).1 (sampleIndex_bounds j).2
      change if s j.castSucc then arrangementForms m j.castSucc p ≤ arrangementOffsets m j.castSucc
        else arrangementOffsets m j.castSucc ≤ arrangementForms m j.castSucc p
      simpa only [hS,arrangementForms_old,arrangementOffsets_old,Bool.false_eq_true,ite_false] using h
    · simpa only [hCut,arrangementForms_cut,arrangementOffsets_cut,ite_true] using hQ

private theorem shell_vertex_iff {m : ℕ} {s : Fin (m+1) → Bool}
    (hCut : s (Fin.last m) = true) (hS : ∀ i : Fin m, s i.castSucc = false)
    (p : Coefficients) :
    vertex605 (region605 (arrangementForms m) (arrangementOffsets m) s) p ↔
      (cutValue m p ≤ 1 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ m → -(k : ℝ)^3 ≤ eval k p) ∧
        (activeLabels m p).card = 3 := by
  rw [vertex_iff_card_activePlanes (arrangement_simple m),mem_shell_region_iff hCut hS]
  simp only [activeLabels,Finset.card_map]

/-- The vertices of the shell which do not use the cut are the first
sample plane intersected with each consecutive pair after it. -/
theorem shell_old_vertex_iff {m : ℕ} {s : Fin (m+1) → Bool}
    (hCut : s (Fin.last m) = true) (hS : ∀ i : Fin m, s i.castSucc = false)
    (p : Coefficients) :
    (vertex605 (region605 (arrangementForms m) (arrangementOffsets m) s) p ∧ cutValue m p ≠ 1) ↔
      ∃ b : ℕ, 2 ≤ b ∧ b < m ∧ p = triplePoint 1 b (b+1 : ℕ) := by
  constructor
  · rintro ⟨hp,hNoCut⟩
    obtain ⟨hIn,hCard⟩ := (shell_vertex_iff hCut hS p).mp hp
    let t := (activeLabels m p).orderEmbOfFin hCard
    have hMem (i : Fin 3) : t i ∈ activeLabels m p := Finset.orderEmbOfFin_mem _ _ _
    have hBounds (i : Fin 3) : 1 ≤ t i ∧ t i ≤ m := by
      have h := activeLabels_bounds (hMem i)
      have hNe : t i ≠ m+1 := by
        intro he
        exact hNoCut (mem_activeLabels_cut.mp (he ▸ hMem i))
      omega
    have hRoot (i : Fin 3) : (t i : ℝ)^3 + eval (t i) p = 0 := by
      have h := (mem_activeLabels_sample (hBounds i).1 (hBounds i).2).mp (hMem i)
      linarith
    have h01 : t 0 < t 1 := t.strictMono (by decide)
    have h12 : t 1 < t 2 := t.strictMono (by decide)
    have he := eq_triplePoint_of_roots (by exact_mod_cast h01) (by exact_mod_cast h12)
      (hRoot 0) (hRoot 1) (hRoot 2)
    have hShape := (shell_old_sample_signs_iff (hBounds 0).1 h01 h12 (hBounds 2).2).mp
      (he ▸ hIn.2)
    refine ⟨t 1,by omega,by have := (hBounds 2).2; omega,?_⟩
    simpa [hShape.1,hShape.2] using he
  · rintro ⟨b,hLo,hHi,rfl⟩
    let q := triplePoint (1:ℝ) (b : ℝ) (↑(b+1 : ℕ))
    have hNeg : cutValue m q < 0 := cutValue_triplePoint_lt_zero
      ⟨le_rfl,by exact_mod_cast (show 1 ≤ m by omega)⟩
      ⟨by exact_mod_cast (show 1 ≤ b by omega),by exact_mod_cast hHi.le⟩
      ⟨by exact_mod_cast (show 1 ≤ b+1 by omega),by exact_mod_cast (show b+1 ≤ m by omega)⟩
    refine ⟨(shell_vertex_iff hCut hS q).mpr ⟨⟨hNeg.le.trans (by norm_num),?_⟩,?_⟩,by linarith⟩
    · simpa only [q,Nat.cast_one] using (shell_old_sample_signs_iff (by omega) (by omega : 1 < b)
        (by omega : b < b+1) (by omega : b+1 ≤ m)).mpr ⟨rfl,rfl⟩
    · have hSub : ({1,b,b+1} : Finset ℕ) ⊆ activeLabels m q := by
        intro k hk
        simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        apply (mem_activeLabels_sample (by omega) (by omega)).mpr
        simpa only [q,Nat.cast_one] using (sample_root_iff 1 b (b+1) k).mpr hk
      have hCard : ({1,b,b+1} : Finset ℕ).card = 3 :=
        Finset.card_eq_three.mpr ⟨1,b,b+1,by omega,by omega,by omega,rfl⟩
      have hLe : (activeLabels m q).card ≤ 3 := by
        simpa only [activeLabels,Finset.card_map] using card_activePlanes_le (arrangement_simple m) q
      exact le_antisymm hLe (hCard ▸ Finset.card_le_card hSub)

/-- The shell vertices on the cut have a consecutive pair of sample
labels or the pair made by the first and last sample labels. -/
theorem shell_cut_vertex_iff {m : ℕ} {s : Fin (m+1) → Bool}
    (hCut : s (Fin.last m) = true) (hS : ∀ i : Fin m, s i.castSucc = false)
    (p : Coefficients) :
    (vertex605 (region605 (arrangementForms m) (arrangementOffsets m) s) p ∧ cutValue m p = 1) ↔
      ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ m ∧ (b = a+1 ∨ a = 1 ∧ b = m) ∧
        cutValue m p = 1 ∧ eval a p = -(a : ℝ)^3 ∧ eval b p = -(b : ℝ)^3 := by
  constructor
  · rintro ⟨hp,hOnCut⟩
    obtain ⟨hIn,hCard⟩ := (shell_vertex_iff hCut hS p).mp hp
    let S := (activeLabels m p).erase (m+1)
    have hTwo : S.card = 2 := by
      change ((activeLabels m p).erase (m+1)).card = 2
      rw [Finset.card_erase_of_mem (mem_activeLabels_cut.mpr hOnCut),hCard]
    let t := S.orderEmbOfFin hTwo
    have hMem (i : Fin 2) : t i ∈ (activeLabels m p).erase (m+1) := Finset.orderEmbOfFin_mem _ _ _
    have hBound (i : Fin 2) : 1 ≤ t i ∧ t i ≤ m := by
      have ⟨hne,hmem⟩ := Finset.mem_erase.mp (hMem i)
      have h := activeLabels_bounds hmem
      omega
    have hRoot (i : Fin 2) : eval (t i) p = -(t i : ℝ)^3 :=
      (mem_activeLabels_sample (hBound i).1 (hBound i).2).mp (Finset.mem_erase.mp (hMem i)).2
    have hab : t 0 < t 1 := t.strictMono (by decide)
    have hShape := (shell_cut_sample_signs_iff (hBound 0).1 hab (hBound 1).2
      hOnCut (hRoot 0) (hRoot 1)).mp hIn.2
    exact ⟨t 0,t 1,(hBound 0).1,hab,(hBound 1).2,hShape,hOnCut,hRoot 0,hRoot 1⟩
  · rintro ⟨a,b,ha,hab,hb,hShape,hOnCut,hA,hB⟩
    refine ⟨(shell_vertex_iff hCut hS p).mpr ⟨⟨hOnCut.le,?_⟩,?_⟩,hOnCut⟩
    · exact (shell_cut_sample_signs_iff ha hab hb hOnCut hA hB).mpr hShape
    · have hSub : ({a,b,m+1} : Finset ℕ) ⊆ activeLabels m p := by
        intro k hk
        simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · exact (mem_activeLabels_sample ha (hab.le.trans hb)).mpr hA
        · exact (mem_activeLabels_sample (ha.trans hab.le) hb).mpr hB
        · exact mem_activeLabels_cut.mpr hOnCut
      have hCard : ({a,b,m+1} : Finset ℕ).card = 3 :=
        Finset.card_eq_three.mpr ⟨a,b,m+1,by omega,by omega,by omega,rfl⟩
      have hLe : (activeLabels m p).card ≤ 3 := by
        simpa only [activeLabels,Finset.card_map] using card_activePlanes_le (arrangement_simple m) p
      exact le_antisymm hLe (hCard ▸ Finset.card_le_card hSub)

end SpatialMomentNormals
