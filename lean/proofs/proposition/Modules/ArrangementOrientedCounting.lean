import ArrangementFacetCounting

namespace ArrangementIncidence

noncomputable def upNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℝ)
    (x : V) : Finset V := by
  classical
  exact Finset.univ.filter fun y => G.Adj x y ∧ f x < f y

theorem mem_upNeighbors {V : Type*} [Fintype V] {G : SimpleGraph V} {f : V → ℝ} {x y : V} :
    y ∈ upNeighbors G f x ↔ G.Adj x y ∧ f x < f y := by simp [upNeighbors]

theorem sum_up_neighbors_twice {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℝ)
    (hF : Function.Injective f) (degree : ℕ)
    (hDegree : ∀ x, let _ := Classical.decPred (G.Adj x)
      ((Finset.univ : Finset V).filter (G.Adj x)).card = degree) :
    2*(∑ x : V, (upNeighbors G f x).card) = degree*Fintype.card V := by
  classical
  let w (x y : V) : ℕ := if G.Adj x y ∧ f x < f y then 1 else 0
  have hUp (x : V) : (upNeighbors G f x).card = ∑ y : V, w x y := by
    rw [← Finset.card_filter]
    rfl
  have hW (x y : V) : w x y + w y x = if G.Adj x y then 1 else 0 := by
    by_cases h : G.Adj x y
    · have hSymm := h.symm
      have hNe : f x ≠ f y := fun he => h.ne (hF he)
      rcases lt_or_gt_of_ne hNe with he | he <;> simp [w,h,hSymm,he,LT.lt.not_gt he]
    · have hNot : ¬ G.Adj y x := fun he => h he.symm
      simp [w,h,hNot]
  have hRow (x : V) : (∑ y : V, (w x y+w y x)) = degree := by
    simp_rw [hW]
    rw [← Finset.card_filter]
    exact hDegree x
  have hSwap : (∑ x : V, ∑ y : V, w y x) = ∑ x : V, ∑ y : V, w x y := Finset.sum_comm
  have hTotal : (∑ x : V, ∑ y : V, (w x y+w y x)) = degree*Fintype.card V := by
    simp_rw [hRow]
    simp [Nat.mul_comm]
  simp_rw [Finset.sum_add_distrib] at hTotal
  rw [hSwap,← two_mul] at hTotal
  simpa only [hUp] using hTotal

/-- The facet minima at a vertex correspond to the active planes
whose other associated edges all go upwards. -/
theorem card_facetsStartingAt_iff_up {n : ℕ} {a : Forms605 3 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hP : bounded605 (region605 a b s))
    (L : E605 3 →ₗ[ℝ] ℝ) (hL : Function.Injective (fun x : RegionVertex (region605 a b s) => L x.1))
    (x : RegionVertex (region605 a b s)) :
    let _ := regionVerticesFintype hSimple s
    let u := (upNeighbors (regionGraph hSimple s) (fun y => L y.1) x).card
    (facetsStartingAt L x).card = if u=3 then 3 else if u=2 then 1 else 0 := by
  classical
  let V := RegionVertex (region605 a b s)
  let _ : Fintype V := regionVerticesFintype hSimple s
  let G := regionGraph hSimple s
  let T := activePlanes a b x.1
  let U := (Finset.univ : Finset T).filter (fun i => L x.1 < L (neighborForActive hSimple hP x i).1)
  have hT : T.card = 3 := ((vertex_iff_card_activePlanes hSimple s x.1).mp x.2).2
  have hU : U.image (neighborForActive hSimple hP x) = upNeighbors G (fun y => L y.1) x := by
    ext y
    rw [Finset.mem_image,mem_upNeighbors]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨neighborForActive_adj hSimple hP x i,(Finset.mem_filter.mp hi).2⟩
    · rintro ⟨hEdge,hLt⟩
      obtain ⟨i,hi,he⟩ := inter_active_eq_erase_for_neighbor hSimple hEdge
      have h := eq_neighborForActive_of_inter hSimple hP x y ⟨i,hi⟩ he
      refine ⟨⟨i,hi⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,h.symm⟩
      rwa [← h]
  let starts := (Finset.univ : Finset T).filter (fun i => Finset.univ.erase i ⊆ U)
  let f : T ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  have hStarts : starts.map f = facetsStartingAt L x := by
    ext i
    simp only [Finset.mem_map,starts,facetsStartingAt,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,hj,rfl⟩
      refine ⟨j.2,(facet_min_iff_neighbors hSimple hP L hL x j).mpr ?_⟩
      intro k hk
      exact (Finset.mem_filter.mp (hj (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩))).2
    · rintro ⟨hi,hMin⟩
      let j : T := ⟨i,hi⟩
      refine ⟨j,?_,rfl⟩
      intro k hk
      have hM := (facet_min_iff_neighbors hSimple hP L hL x j).mp hMin k (Finset.mem_erase.mp hk).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hM⟩
  change (facetsStartingAt L x).card =
    if (upNeighbors G (fun y => L y.1) x).card=3 then 3
    else if (upNeighbors G (fun y => L y.1) x).card=2 then 1 else 0
  rw [← hStarts,Finset.card_map,← hU,Finset.card_image_of_injective _ (neighborForActive_injective hSimple hP x)]
  exact card_face_starts (by simpa only [Fintype.card_coe] using hT) U

end ArrangementIncidence
