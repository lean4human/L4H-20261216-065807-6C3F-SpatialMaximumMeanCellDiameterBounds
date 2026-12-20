import SpatialShellVertices

namespace SpatialMomentNormals

open ArrangementIncidence

private theorem activeLabels_card_le (m : ℕ) (p : Coefficients) :
    (activeLabels m p).card ≤ 3 := by
  simpa only [activeLabels,Finset.card_map] using card_activePlanes_le (arrangement_simple m) p

theorem activeLabels_eq_of_three {m : ℕ} {p : Coefficients} {T : Finset ℕ}
    (hT : T.card = 3) (hSub : T ⊆ activeLabels m p) : activeLabels m p = T := by
  apply (Finset.eq_of_subset_of_card_le hSub ?_).symm
  rw [hT]
  exact activeLabels_card_le m p

theorem activeLabels_shell_old {m b : ℕ} (hLo : 2 ≤ b) (hHi : b < m) :
    activeLabels m (triplePoint 1 b (b+1 : ℕ)) = {1,b,b+1} := by
  apply activeLabels_eq_of_three
  · exact Finset.card_eq_three.mpr ⟨1,b,b+1,by omega,by omega,by omega,rfl⟩
  · intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    apply (mem_activeLabels_sample (by omega) (by omega)).mpr
    simpa only [Nat.cast_one] using (sample_root_iff 1 b (b+1) k).mpr hk

theorem activeLabels_at_cut_pair {m a b : ℕ} {p : Coefficients}
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ m)
    (hCut : cutValue m p = 1) (hA : eval a p = -(a : ℝ)^3) (hB : eval b p = -(b : ℝ)^3) :
    activeLabels m p = {a,b,m+1} := by
  apply activeLabels_eq_of_three
  · exact Finset.card_eq_three.mpr ⟨a,b,m+1,by omega,by omega,by omega,rfl⟩
  · intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact (mem_activeLabels_sample ha (hab.le.trans hb)).mpr hA
    · exact (mem_activeLabels_sample (ha.trans hab.le) hb).mpr hB
    · exact mem_activeLabels_cut.mpr hCut

theorem eq_of_activeLabels_eq {m : ℕ} {p q : Coefficients}
    (hCard : (activeLabels m p).card = 3) (hEq : activeLabels m p = activeLabels m q) :
    p = q := by
  have hT : (activePlanes (arrangementForms m) (arrangementOffsets m) p).card = 3 := by
    simpa only [activeLabels,Finset.card_map] using hCard
  have hActEq : activePlanes (arrangementForms m) (arrangementOffsets m) p =
      activePlanes (arrangementForms m) (arrangementOffsets m) q :=
    Finset.map_injective (labelPlane m) hEq
  obtain ⟨v,_,hUnique⟩ := (arrangement_simple m).2.1
    (activePlanes (arrangementForms m) (arrangementOffsets m) p) hT
  exact (hUnique p (fun i hi => (mem_activePlanes _ _ _ _).mp hi)).trans
    (hUnique q (fun i hi => (mem_activePlanes _ _ _ _).mp (hActEq ▸ hi))).symm

theorem labeled_edge_iff {m : ℕ} {s : Fin (m+1) → Bool} {p q : Coefficients}
    (hp : vertex605 (region605 (arrangementForms m) (arrangementOffsets m) s) p)
    (hq : vertex605 (region605 (arrangementForms m) (arrangementOffsets m) s) q) :
    edge605 (region605 (arrangementForms m) (arrangementOffsets m) s) p q ↔
      (activeLabels m p ∩ activeLabels m q).card = 2 := by
  rw [edge_iff_card_common_activePlanes (arrangement_simple m) hp hq]
  rw [activeLabels,activeLabels,← Finset.map_inter,Finset.card_map]
  omega

def shellIndexValid (m : ℕ) (v : Bool × ℕ) : Prop :=
  if v.1 then 1 ≤ v.2 ∧ v.2 ≤ m else 2 ≤ v.2 ∧ v.2 < m

def shellLabelSet (m : ℕ) (v : Bool × ℕ) : Finset ℕ :=
  if v.1 then
    if v.2 = m then {1,m,m+1} else {v.2,v.2+1,m+1}
  else {1,v.2,v.2+1}

theorem labels_of_shell_vertex {m : ℕ} {s : Fin (m+1) → Bool}
    (hCut : s (Fin.last m) = true) (hS : ∀ i : Fin m, s i.castSucc = false)
    {p : Coefficients} (hp : vertex605 (region605 (arrangementForms m) (arrangementOffsets m) s) p) :
    ∃ v : Bool × ℕ, shellIndexValid m v ∧ activeLabels m p = shellLabelSet m v := by
  by_cases hOn : cutValue m p = 1
  · obtain ⟨a,b,ha,hab,hb,hShape,_,hA,hB⟩ :=
      (shell_cut_vertex_iff hCut hS p).mp ⟨hp,hOn⟩
    have hLab := activeLabels_at_cut_pair ha hab hb hOn hA hB
    rcases hShape with rfl | ⟨rfl,hEnd⟩
    · have hNe : a ≠ m := by omega
      exact ⟨(true,a),by simp [shellIndexValid,ha,(hab.le.trans hb)],
        by simpa [shellLabelSet,hNe] using hLab⟩
    · rw [hEnd] at hLab
      exact ⟨(true,m),by simp [shellIndexValid,show 1 ≤ m by omega],
        by simpa [shellLabelSet] using hLab⟩
  · obtain ⟨b,hLo,hHi,rfl⟩ := (shell_old_vertex_iff hCut hS p).mp ⟨hp,hOn⟩
    exact ⟨(false,b),by simp [shellIndexValid,hLo,hHi],
      by simpa [shellLabelSet] using activeLabels_shell_old hLo hHi⟩

theorem exists_shell_vertex_with_labels {m : ℕ} (hm : 3 ≤ m) {s : Fin (m+1) → Bool}
    (hCut : s (Fin.last m) = true) (hS : ∀ i : Fin m, s i.castSucc = false)
    (v : Bool × ℕ) (hV : shellIndexValid m v) :
    ∃ p, vertex605 (region605 (arrangementForms m) (arrangementOffsets m) s) p ∧
      activeLabels m p = shellLabelSet m v := by
  rcases v with ⟨top,j⟩
  cases top
  · have hj : 2 ≤ j ∧ j < m := by simpa [shellIndexValid] using hV
    let p := triplePoint (1 : ℝ) (j : ℝ) (↑(j+1 : ℕ))
    have hP := (shell_old_vertex_iff hCut hS p).mpr ⟨j,hj.1,hj.2,rfl⟩
    exact ⟨p,hP.1,by simpa [p,shellLabelSet] using activeLabels_shell_old hj.1 hj.2⟩
  · have hj : 1 ≤ j ∧ j ≤ m := by simpa [shellIndexValid] using hV
    have exists_pair (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ m)
        (hPair : b = a+1 ∨ a = 1 ∧ b = m) :
        ∃ p, vertex605 (region605 (arrangementForms m) (arrangementOffsets m) s) p ∧
          activeLabels m p = {a,b,m+1} := by
      obtain ⟨q,hQ,hA,hB,_⟩ := cut_vertex_negative_iff ha hab hb
      exact ⟨q,((shell_cut_vertex_iff hCut hS q).mpr ⟨a,b,ha,hab,hb,hPair,hQ,hA,hB⟩).1,
        activeLabels_at_cut_pair ha hab hb hQ hA hB⟩
    by_cases he : j = m
    · subst j
      simpa [shellLabelSet] using exists_pair 1 m (by omega) (by omega) le_rfl (Or.inr ⟨rfl,rfl⟩)
    · simpa [shellLabelSet,he] using exists_pair j (j+1) hj.1 (by omega) (by omega) (Or.inl rfl)

end SpatialMomentNormals
