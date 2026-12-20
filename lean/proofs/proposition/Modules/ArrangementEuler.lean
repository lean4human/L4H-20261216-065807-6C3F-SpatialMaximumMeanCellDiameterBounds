import ArrangementOrientedCounting

namespace ArrangementIncidence

/-- Counting the lowest vertex on each facet gives the vertex--facet
relation for a simple bounded three-dimensional cell. -/
theorem twice_facets_eq_vertices_add_four {n : ℕ} {a : Forms605 3 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hCell : s ∈ cells605 a b) :
    let _ := regionVerticesFintype hSimple s
    2*(cellFacetIndices a b s).card = Fintype.card (RegionVertex (region605 a b s))+4 := by
  classical
  let P := region605 a b s
  let V := RegionVertex P
  let _ : Fintype V := regionVerticesFintype hSimple s
  have hData := hCell
  simp only [cells605,Finset.mem_filter,Finset.mem_univ,true_and] at hData
  obtain ⟨⟨p,hStrict⟩,hBound⟩ := hData
  have hp : p ∈ P := by
    intro i
    have he := hStrict i
    cases hi : s i <;> simp [hi] at he ⊢ <;> exact he.le
  obtain ⟨L,hL⟩ := exists_form_injective_on_vertices hSimple s
  obtain ⟨bot,hBot,hMin⟩ := exists_vertex_maximizing hBound ⟨p,hp⟩ (-L)
  obtain ⟨top,hTop,hMax⟩ := exists_vertex_maximizing hBound ⟨p,hp⟩ L
  let G := regionGraph hSimple s
  let lo : V := ⟨bot,hBot⟩
  let hi : V := ⟨top,hTop⟩
  let f (x : V) := L x.1
  let up (x : V) := upNeighbors G f x
  let near (x : V) := (Finset.univ : Finset V).filter (G.Adj x)
  have hNear (x : V) : (near x).card = 3 := card_neighbors_eq_dimension hSimple hBound x
  have hLo (x : V) : f lo ≤ f x := by
    have h := hMin x.1 x.2.1
    simpa [f,lo] using h
  have hHi (x : V) : f x ≤ f hi := hMax x.1 x.2.1
  have hSep : lo ≠ hi := by
    intro h
    have hN : (near lo).Nonempty := Finset.card_pos.mp (by rw [hNear]; decide)
    obtain ⟨z,hz⟩ := hN
    have he : f lo = f z := le_antisymm (hLo z) (h ▸ hHi z)
    exact (Finset.mem_filter.mp hz).2.ne (hL he)
  have hSub (x : V) : up x ⊆ near x := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_upNeighbors.mp hy).1⟩
  have hUpLo : (up lo).card = 3 := by
    have hEq : up lo = near lo := by
      ext y
      constructor
      · exact fun hy => hSub lo hy
      · intro hm
        have he := (Finset.mem_filter.mp hm).2
        exact mem_upNeighbors.mpr ⟨he,lt_of_le_of_ne (hLo y) (fun h => he.ne (hL h))⟩
    rw [hEq,hNear]
  have hUpHi : (up hi).card = 0 := by
    have he : up hi = ∅ := Finset.eq_empty_of_forall_notMem (fun y hy =>
      (mem_upNeighbors.mp hy).2.not_ge (hHi y))
    rw [he,Finset.card_empty]
  have hMiddle (x : V) (hxl : x ≠ lo) (hxh : x ≠ hi) :
      1 ≤ (up x).card ∧ (up x).card ≤ 2 := by
    have hHigher : L x.1 < L top := lt_of_le_of_ne (hHi x) (fun h => hxh (hL h))
    obtain ⟨y,hy,hEdge,hyUp⟩ := exists_improving_edge hSimple hBound x.2 hTop.1 L hHigher
    have hUp : (up x).Nonempty := ⟨⟨y,hy⟩,mem_upNeighbors.mpr ⟨hEdge,hyUp⟩⟩
    have hLower : (-L) x.1 < (-L) bot := by
      have h := lt_of_le_of_ne (hLo x) (fun h => hxl (hL h.symm))
      simpa [f,lo] using h
    obtain ⟨z,hz,hEdge',hzDown⟩ := exists_improving_edge hSimple hBound x.2 hBot.1 (-L) hLower
    have hZ : (⟨z,hz⟩ : V) ∈ near x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hEdge'⟩
    have hNot : (⟨z,hz⟩ : V) ∉ up x := by
      intro he
      have h := (mem_upNeighbors.mp he).2
      change L x.1 < L z at h
      simp only [LinearMap.neg_apply] at hzDown
      linarith
    have hStrictSub : up x ⊂ near x := Finset.ssubset_iff_subset_ne.mpr
      ⟨hSub x,fun he => hNot (he.symm ▸ hZ)⟩
    have hCard := Finset.card_lt_card hStrictSub
    rw [hNear] at hCard
    exact ⟨Finset.card_pos.mpr hUp,by omega⟩
  have hLocal (x : V) :
      2*(facetsStartingAt L x).card+2 =
        2*(up x).card+(if x=lo then 2 else 0)+(if x=hi then 2 else 0) := by
    have hF := card_facetsStartingAt_iff_up hSimple hBound L hL x
    change (facetsStartingAt L x).card = if (up x).card=3 then 3 else if (up x).card=2 then 1 else 0 at hF
    rw [hF]
    by_cases h₀ : x=lo
    · subst x
      simp [hUpLo,hSep]
    · by_cases h₁ : x=hi
      · subst x
        simp [hUpHi,h₀]
      · have hU := hMiddle x h₀ h₁
        have hNe : (up x).card ≠ 3 := by omega
        by_cases h : (up x).card=2
        · simp [h₀,h₁,h]
        · have hOne : (up x).card=1 := by omega
          simp [h₀,h₁,hOne]
  have hSum := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl
    (fun x _ => hLocal x)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at hSum
  have hTwo (y : V) : (∑ x : V, if x=y then (2 : ℕ) else 0) = 2 := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hB
      simp [hB]
    · simp
  change 2*(∑ x : V, (facetsStartingAt L x).card)+Fintype.card V*2 =
    2*(∑ x : V, (up x).card)+(∑ x : V, if x=lo then 2 else 0)+
      (∑ x : V, if x=hi then 2 else 0) at hSum
  have hLeft := sum_facetsStartingAt hSimple s L hL
  have hRight := sum_up_neighbors_twice G f hL 3 hNear
  change (∑ x : V, (facetsStartingAt L x).card) = (cellFacetIndices a b s).card at hLeft
  change 2*(∑ x : V, (up x).card) = 3*Fintype.card V at hRight
  rw [hLeft,hRight,hTwo lo,hTwo hi] at hSum
  change 2*(cellFacetIndices a b s).card = Fintype.card V+4
  omega

end ArrangementIncidence
