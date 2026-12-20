import SpatialGapGraphEquiv
import ArrangementDiameterBound

namespace SpatialMomentNormals

open ArrangementIncidence

private theorem representativeReach_iff_vertexWalk {d : ℕ} {P : Set (E605 d)}
    {ab bc : Bool} (point : GapEndpoints → E605 d)
    (hVertex : ∀ v, representativeVertex ab bc v = true → vertex605 P (point v))
    (hSurj : ∀ p, vertex605 P p → ∃ v, representativeVertex ab bc v = true ∧ point v = p)
    (hInj : ∀ {u v}, representativeVertex ab bc u = true →
      representativeVertex ab bc v = true → point u = point v → u = v)
    (hAdj : ∀ {u v}, representativeVertex ab bc u = true →
      representativeVertex ab bc v = true →
      (edge605 P (point u) (point v) ↔ representativeAdjacent ab bc u v = true))
    (k : ℕ) (x y : GapEndpoints) (hx : representativeVertex ab bc x = true)
    (hy : representativeVertex ab bc y = true) :
    representativeReach ab bc x y k = true ↔
      ∃ l ≤ k, vertexWalk P (point x) (point y) l := by
  have zero_walk {u v : GapEndpoints} (hu : representativeVertex ab bc u = true)
      (he : u = v) : vertexWalk P (point u) (point v) 0 := by
    subst v
    exact ⟨fun _ => point u,rfl,rfl,fun _ _ => hVertex u hu,fun j hj => (Nat.not_lt_zero j hj).elim⟩
  induction k generalizing x with
  | zero =>
    constructor
    · intro h
      exact ⟨0,le_rfl,zero_walk hx (of_decide_eq_true h)⟩
    · rintro ⟨l,hl,w,hFirst,hLast,_,_⟩
      have hZero : l = 0 := by omega
      subst l
      exact decide_eq_true (hInj hx hy (hFirst.symm.trans hLast))
  | succ k ih =>
    constructor
    · intro h
      change (decide (x = y) || endpointChoices.any fun z =>
        representativeVertex ab bc z && representativeAdjacent ab bc x z &&
          representativeReach ab bc z y k) = true at h
      rcases Bool.or_eq_true_iff.mp h with he | hAny
      · exact ⟨0,Nat.zero_le _,zero_walk hx (of_decide_eq_true he)⟩
      · obtain ⟨z,_,hz⟩ := List.any_eq_true.mp hAny
        obtain ⟨hBoth,hZY⟩ := Bool.and_eq_true_iff.mp hz
        obtain ⟨hZ,hXZ⟩ := Bool.and_eq_true_iff.mp hBoth
        obtain ⟨l,hl,w,hFirst,hLast,hVertices,hEdges⟩ := (ih z hZ).mp hZY
        let path : ℕ → E605 d
          | 0 => point x
          | j+1 => w j
        refine ⟨l+1,by omega,path,rfl,hLast,?_,?_⟩
        · intro j hj
          cases j with
          | zero => exact hVertex x hx
          | succ j => exact hVertices j (by omega)
        · intro j hj
          cases j with
          | zero =>
            change edge605 P (point x) (w 0)
            rw [hFirst]
            exact (hAdj hx hZ).mpr hXZ
          | succ j => exact hEdges j (by omega)
    · rintro ⟨l,hl,w,hFirst,hLast,hVertices,hEdges⟩
      change (decide (x = y) || endpointChoices.any fun z =>
        representativeVertex ab bc z && representativeAdjacent ab bc x z &&
          representativeReach ab bc z y k) = true
      apply Bool.or_eq_true_iff.mpr
      cases l with
      | zero => exact Or.inl (decide_eq_true (hInj hx hy (hFirst.symm.trans hLast)))
      | succ l =>
        obtain ⟨z,hZ,hPoint⟩ := hSurj (w 1) (hVertices 1 (by omega))
        have hXZ : edge605 P (point x) (point z) := by
          rw [hPoint,← hFirst]
          exact hEdges 0 (by omega)
        have hZY := (ih z hZ).mpr
          ⟨l,by omega,fun j => w (j+1),hPoint.symm,hLast,
            fun j hj => hVertices (j+1) (by omega),fun j hj => hEdges (j+1) (by omega)⟩
        exact Or.inr (List.any_eq_true.mpr ⟨z,mem_endpointChoices z,
          Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hZ,(hAdj hx hZ).mp hXZ⟩,hZY⟩⟩)

theorem diam_eq_representative {d : ℕ} {P : Set (E605 d)} {ab bc : Bool}
    (point : GapEndpoints → E605 d)
    (hVertex : ∀ v, representativeVertex ab bc v = true → vertex605 P (point v))
    (hSurj : ∀ p, vertex605 P p → ∃ v, representativeVertex ab bc v = true ∧ point v = p)
    (hInj : ∀ {u v}, representativeVertex ab bc u = true →
      representativeVertex ab bc v = true → point u = point v → u = v)
    (hAdj : ∀ {u v}, representativeVertex ab bc u = true →
      representativeVertex ab bc v = true →
      (edge605 P (point u) (point v) ↔ representativeAdjacent ab bc u v = true)) :
    diam605 P = representativeDiameter ab bc := by
  let bound := representativeDiameter ab bc
  have hReach := representativeReach_iff_vertexWalk point hVertex hSurj @hInj @hAdj
  let good := {k : ℕ | ∀ x y, vertex605 P x → vertex605 P y →
    ∃ l : ℕ, l ≤ k ∧ vertexWalk P x y l}
  obtain ⟨hUpper,x,y,hX,hY,hFar⟩ := representative_diameter_checked ab bc
  have hGood : bound ∈ good := by
    intro p q hp hq
    obtain ⟨u,hU,rfl⟩ := hSurj p hp
    obtain ⟨v,hV,rfl⟩ := hSurj q hq
    exact (hReach bound u v hU hV).mp (hUpper u v hU hV)
  change sInf good = bound
  refine le_antisymm (Nat.sInf_le hGood) ?_
  by_contra! hLess
  have hInf : sInf good ∈ good := Nat.sInf_mem ⟨bound,hGood⟩
  obtain ⟨l,hl,hWalk⟩ := hInf (point x) (point y) (hVertex x hX) (hVertex y hY)
  have he := (hReach (bound-1) x y hX hY).mpr ⟨l,by omega,hWalk⟩
  rw [hFar] at he
  contradiction

/-- Each successive pair of gaps reduces the diameter of this class of
chambers by one, from three when no gaps share an endpoint. -/
theorem three_gap_diameter {m a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (hc : c < m) {s : Fin (m+1) → Bool} (hCut : s (Fin.last m) = true)
    (hS : ∀ i : Fin m, s i.castSucc = decide
      (sampleIndex i ≤ a ∨ b < sampleIndex i ∧ sampleIndex i ≤ c))
    (hCell : s ∈ cells605 (arrangementForms m) (arrangementOffsets m)) :
    diam605 (region605 (arrangementForms m) (arrangementOffsets m) s) =
      representativeDiameter (decide (a+1=b)) (decide (b+1=c)) := by
  exact diam_eq_representative (endpointPoint a b c)
    (endpointPoint_vertex ha hab hbc hc hCut hS)
    (fun _ => exists_endpointPoint_of_vertex ha hab hbc hc hS hCell)
    (endpointPoint_inj hab hbc) (endpointPoint_edge_iff ha hab hbc hc hCut hS)

end SpatialMomentNormals
