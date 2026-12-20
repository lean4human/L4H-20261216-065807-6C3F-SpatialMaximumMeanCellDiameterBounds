import SpatialCapNormalization
import SpatialThreeGapDiameter

namespace SpatialMomentNormals

open ArrangementIncidence

/-- The capped two-gap chamber has exactly the graph of the endpoint
choices for the two gaps and the plane meeting the remaining root. -/
theorem two_gap_diameter {m a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b < m)
    (hSafe : a ≠ 1 ∨ b+1 ≠ m) :
    diam605 (region605 (arrangementForms m) (arrangementOffsets m) (twoGapSigns m a b)) =
      representativeDiameter (decide (a=1)) (decide (a+1=b)) := by
  classical
  let P := region605 (arrangementForms m) (arrangementOffsets m) (twoGapSigns m a b)
  let first := decide (a=1)
  let second := decide (a+1=b)
  have exists_point (v : GapEndpoints) (hv : representativeVertex first second v = true) :
      ∃ p, vertex605 P p ∧ activeLabels m p = capRepresentativeLabels m a b v := by
    have hValid := (capRepresentative_valid_iff ha hab v).mp hv
    have hA : a+v.2.1.toNat = a ∨ a+v.2.1.toNat = a+1 := by cases v.2.1 <;> simp
    have hB : b+v.2.2.toNat = b ∨ b+v.2.2.toNat = b+1 := by cases v.2.2 <;> simp
    have hOn : (!v.1)=true ∨ 1 < a+v.2.1.toNat := by simpa using hValid.2
    exact exists_twoGap_vertex_with_labels ha hab hb hSafe hA hB hValid.1 hOn
  let point (v : GapEndpoints) : Coefficients :=
    if hv : representativeVertex first second v = true then Classical.choose (exists_point v hv)
    else 0
  have hPoint (v : GapEndpoints) (hv : representativeVertex first second v = true) :
      vertex605 P (point v) ∧ activeLabels m (point v) = capRepresentativeLabels m a b v := by
    simp only [point,dite_eq_left hv]
    exact Classical.choose_spec (exists_point v hv)
  have hLabelCard (p : Coefficients) (hp : vertex605 P p) : (activeLabels m p).card = 3 := by
    have h := (vertex_iff_card_activePlanes (arrangement_simple m) (twoGapSigns m a b) p).mp hp
    simpa only [activeLabels,Finset.card_map] using h.2
  have hSurj (p : Coefficients) (hp : vertex605 P p) :
      ∃ v, representativeVertex first second v = true ∧ point v = p := by
    obtain ⟨A,B,on,hA,hB,hAB,hOn,hLabels⟩ := labels_of_twoGap_vertex ha hab hb hSafe hp
    obtain ⟨v,hv⟩ : ∃ v : Bool, A = a+v.toNat := by
      rcases hA with rfl | rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    obtain ⟨w,hw⟩ : ∃ w : Bool, B = b+w.toNat := by
      rcases hB with rfl | rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    let endpoint : GapEndpoints := (!on,v,w)
    have hRep : representativeVertex first second endpoint = true := by
      apply (capRepresentative_valid_iff ha hab endpoint).mpr
      simpa [capRepresentativeValid,endpoint,← hv,← hw] using And.intro hAB hOn
    refine ⟨endpoint,hRep,?_⟩
    apply eq_of_activeLabels_eq (hLabelCard _ (hPoint _ hRep).1)
    rw [(hPoint _ hRep).2,hLabels]
    simp [capRepresentativeLabels,endpoint,← hv,← hw]
  have hInj {u v : GapEndpoints} (hu : representativeVertex first second u = true)
      (hv : representativeVertex first second v = true) (he : point u = point v) : u = v := by
    apply capRepresentative_labels_injective hab hb
      ((capRepresentative_valid_iff ha hab u).mp hu) ((capRepresentative_valid_iff ha hab v).mp hv)
    rw [← (hPoint u hu).2,← (hPoint v hv).2,he]
  have hEdge {u v : GapEndpoints} (hu : representativeVertex first second u = true)
      (hv : representativeVertex first second v = true) :
      edge605 P (point u) (point v) ↔ representativeAdjacent first second u v = true := by
    rw [labeled_edge_iff (hPoint u hu).1 (hPoint v hv).1,(hPoint u hu).2,(hPoint v hv).2]
    exact (capRepresentative_adj_iff ha hab hb u v).symm
  exact diam_eq_representative point (fun v hv => (hPoint v hv).1) hSurj @hInj @hEdge

end SpatialMomentNormals
