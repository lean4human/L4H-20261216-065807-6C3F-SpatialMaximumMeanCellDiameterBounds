import SpatialShellLower
import ArrangementDiameterBound

namespace SpatialMomentNormals

open ArrangementIncidence

/-- The shell cut out above all sample planes has diameter
the ceiling of half the number of sample planes. -/
theorem shellCell_diameter {m : ℕ} (hm : 4 ≤ m) {s : Fin (m+1) → Bool}
    (hCut : s (Fin.last m) = true) (hS : ∀ i : Fin m, s i.castSucc = false) :
    diam605 (region605 (arrangementForms m) (arrangementOffsets m) s) = (m+1)/2 := by
  classical
  let P := region605 (arrangementForms m) (arrangementOffsets m) s
  let getPoint (v : ShellIndex) : Coefficients :=
    if hv : shellIndexValid m v then
      Classical.choose (exists_shell_vertex_with_labels (by omega) hCut hS v hv)
    else 0
  let getIndex (p : Coefficients) : ShellIndex :=
    if hp : vertex605 P p then Classical.choose (labels_of_shell_vertex hCut hS hp)
    else (true,1)
  have hPoint (v : ShellIndex) (hv : shellIndexValid m v) :
      vertex605 P (getPoint v) ∧ activeLabels m (getPoint v) = shellLabelSet m v := by
    simp only [getPoint,dite_eq_left hv]
    exact Classical.choose_spec (exists_shell_vertex_with_labels (by omega) hCut hS v hv)
  have hIndex (p : Coefficients) (hp : vertex605 P p) :
      shellIndexValid m (getIndex p) ∧ activeLabels m p = shellLabelSet m (getIndex p) := by
    simp only [getIndex,dite_eq_left hp]
    exact Classical.choose_spec (labels_of_shell_vertex hCut hS hp)
  have hAtPoint (v : ShellIndex) (hv : shellIndexValid m v) : getIndex (getPoint v) = v := by
    have h := hIndex (getPoint v) (hPoint v hv).1
    exact shellLabelSet_injective hm h.1 hv (h.2.symm.trans (hPoint v hv).2)
  have hAtIndex (p : Coefficients) (hp : vertex605 P p) : getPoint (getIndex p) = p := by
    have h := hPoint (getIndex p) (hIndex p hp).1
    have hCard := ((vertex_iff_card_activePlanes (arrangement_simple m) s p).mp hp).2
    apply (eq_of_activeLabels_eq (p := p) (q := getPoint (getIndex p)) ?_
      ((hIndex p hp).2.trans h.2.symm)).symm
    simpa only [activeLabels,Finset.card_map] using hCard
  have hEdge {u v : ShellIndex} (hu : shellIndexValid m u) (hv : shellIndexValid m v) :
      edge605 P (getPoint u) (getPoint v) ↔ shellNeighbors m u v := by
    rw [labeled_edge_iff (hPoint u hu).1 (hPoint v hv).1,(hPoint u hu).2,(hPoint v hv).2]
    exact (shellNeighbors_iff_labels hm hu hv).symm
  have hWalkUp {p q : Coefficients} (hp : vertex605 P p) (hq : vertex605 P q)
      {k : ℕ} (h : shellWalk m (getIndex p) (getIndex q) k) :
      vertexWalk P p q k := by
    obtain ⟨w,hw0,hwk,hV,hE⟩ := h
    refine ⟨fun j => getPoint (w j),?_,?_,?_,?_⟩
    · simp [hw0,hAtIndex p hp]
    · simp [hwk,hAtIndex q hq]
    · exact fun j hj => (hPoint _ (hV j hj)).1
    · exact fun j hj => (hEdge (hV j (by omega)) (hV (j+1) (by omega))).mpr (hE j hj)
  have hWalkDown {u v : ShellIndex} (hu : shellIndexValid m u) (hv : shellIndexValid m v)
      {k : ℕ} (h : vertexWalk P (getPoint u) (getPoint v) k) : shellWalk m u v k := by
    obtain ⟨w,hw0,hwk,hV,hE⟩ := h
    refine ⟨fun j => getIndex (w j),?_,?_,?_,?_⟩
    · simp [hw0,hAtPoint u hu]
    · simp [hwk,hAtPoint v hv]
    · exact fun j hj => (hIndex _ (hV j hj)).1
    · intro j hj
      have hp := hV j (by omega)
      have hq := hV (j+1) (by omega)
      apply (hEdge (hIndex _ hp).1 (hIndex _ hq).1).mp
      rw [hAtIndex (w j) hp,hAtIndex (w (j+1)) hq]
      exact hE j hj
  let good := {k : ℕ | ∀ p q, vertex605 P p → vertex605 P q → ∃ l ≤ k, vertexWalk P p q l}
  have hGood : (m+1)/2 ∈ good := by
    intro p q hp hq
    obtain ⟨k,hk,hW⟩ := shell_walk_upper hm (hIndex p hp).1 (hIndex q hq).1
    exact ⟨k,hk,hWalkUp hp hq hW⟩
  change sInf good = (m+1)/2
  refine le_antisymm (Nat.sInf_le hGood) ?_
  obtain ⟨u,v,hU,hV,hFar⟩ := shell_walk_lower hm
  have hInf := Nat.sInf_mem ⟨_,hGood⟩
  obtain ⟨l,hl,hW⟩ := hInf (getPoint u) (getPoint v) (hPoint u hU).1 (hPoint v hV).1
  exact (hFar l (hWalkDown hU hV hW)).trans hl

end SpatialMomentNormals
