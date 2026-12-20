import ArrangementVertexDirections
import SpatialBoundedSide

namespace ArrangementIncidence

/-- Releasing one active inequality at a simple vertex determines a
ray whose maximal feasible point is adjacent to the vertex. -/
theorem exists_edge_endpoint {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hP : bounded605 (region605 a b s))
    {x v : E605 d} (hx : vertex605 (region605 a b s) x)
    {i : Fin n} (hi : i ∈ activePlanes a b x) (hI : inwardForm a s i v = 1)
    (hOther : ∀ j ∈ activePlanes a b x, j ≠ i → inwardForm a s j v = 0) :
    ∃ t : ℝ, 0 < t ∧ vertex605 (region605 a b s) (x+t • v) ∧
      edge605 (region605 a b s) x (x+t • v) ∧
      activePlanes a b x ∩ activePlanes a b (x+t • v) = (activePlanes a b x).erase i ∧
      ∀ r : ℝ, x+r • v ∈ region605 a b s → r ≤ t := by
  classical
  let T := activePlanes a b x
  have hCard : T.card = d := ((vertex_iff_card_activePlanes hSimple s x).mp hx).2
  have hdx : 0 < d := by
    have hT : 0 < T.card := Finset.card_pos.mpr ⟨i,hi⟩
    omega
  let f := inwardForm a s
  let c := inwardOffset b s
  have hc : ∀ j, c j ≤ f j x := (mem_region_iff_inward a b s x).mp hx.1
  have hSlope (j : Fin n) (hj : j ∈ T) : 0 ≤ f j v := by
    by_cases he : j = i
    · subst j
      change 0 ≤ inwardForm a s i v
      rw [hI]
      norm_num
    · change 0 ≤ inwardForm a s j v
      rw [hOther j hj he]
  have hV : v ≠ 0 := fun he => by
    rw [he,map_zero] at hI
    norm_num at hI
  let blockers := Finset.univ.filter (fun j => f j v < 0)
  have hBlock : blockers.Nonempty := by
    by_contra hEmpty
    apply SpatialMomentNormals.not_bounded_of_ray hx.1 hV ?_ hP
    intro j
    have hPos : 0 ≤ f j v := by
      by_contra! hNeg
      exact hEmpty ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hNeg⟩⟩
    cases hs : s j <;> simpa [f,inwardForm,hs] using hPos
  let travel (j : Fin n) := (f j x-c j)/(-f j v)
  obtain ⟨j,hj,hMin⟩ := blockers.exists_min_image travel hBlock
  have hNegative (k : Fin n) (hk : k ∈ blockers) : f k v < 0 := (Finset.mem_filter.mp hk).2
  have hNeg := hNegative j hj
  have hjT : j ∉ T := fun hjT => hNeg.not_ge (hSlope j hjT)
  have hPos : 0 < f j x-c j := by
    apply sub_pos.mpr
    apply lt_of_le_of_ne (hc j)
    intro he
    exact hjT ((mem_activePlanes a b x j).mpr ((inward_tight_iff a b s x j).mp he.symm))
  let t := travel j
  have ht : 0 < t := div_pos hPos (neg_pos.mpr hNeg)
  let z := x+t • v
  have hEval (k : Fin n) : f k z = f k x+t*f k v := by
    change f k (x+t • v) = _
    rw [map_add,map_smul,smul_eq_mul]
  have hz : z ∈ region605 a b s := by
    apply (mem_region_iff_inward a b s z).mpr
    intro k
    change c k ≤ f k z
    rw [hEval]
    by_cases hk : f k v < 0
    · have hK := hMin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
      change t ≤ (f k x-c k)/(-f k v) at hK
      have hMul := (le_div_iff₀ (neg_pos.mpr hk)).mp hK
      linarith
    · linarith [mul_nonneg ht.le (le_of_not_gt hk),hc k]
  have hjZ : j ∈ activePlanes a b z := by
    have hTravel : t*(-f j v)=f j x-c j := div_mul_cancel₀ _ (neg_ne_zero.mpr hNeg.ne)
    have hEq : f j z = c j := by rw [hEval]; linarith
    exact (mem_activePlanes a b z j).mpr ((inward_tight_iff a b s z j).mp hEq)
  have hRest : T.erase i ⊆ activePlanes a b z := by
    intro k hk
    obtain ⟨hkne,hkT⟩ := Finset.mem_erase.mp hk
    have hEq : f k x = c k :=
      (inward_tight_iff a b s x k).mpr ((mem_activePlanes a b x k).mp hkT)
    have hZero : f k v = 0 := hOther k hkT hkne
    have he : f k z = c k := by rw [hEval,hZero,mul_zero,add_zero,hEq]
    exact (mem_activePlanes a b z k).mpr ((inward_tight_iff a b s z k).mp he)
  have hiZ : i ∉ activePlanes a b z := by
    intro he
    have hX : f i x = c i :=
      (inward_tight_iff a b s x i).mpr ((mem_activePlanes a b x i).mp hi)
    have hZ : f i z = c i :=
      (inward_tight_iff a b s z i).mpr ((mem_activePlanes a b z i).mp he)
    have hOne : f i v = 1 := hI
    rw [hEval,hX,hOne,mul_one] at hZ
    linarith
  have hzCard : (activePlanes a b z).card = d := by
    have hSub : insert j (T.erase i) ⊆ activePlanes a b z := Finset.insert_subset_iff.mpr ⟨hjZ,hRest⟩
    have hC := Finset.card_le_card hSub
    rw [Finset.card_insert_of_notMem (fun he => hjT (Finset.mem_erase.mp he).2),
      Finset.card_erase_of_mem hi,hCard] at hC
    exact le_antisymm (card_activePlanes_le hSimple z) (by omega)
  have hzVertex := (vertex_iff_card_activePlanes hSimple s z).mpr ⟨hz,hzCard⟩
  have hInter : activePlanes a b x ∩ activePlanes a b z = T.erase i := by
    ext k
    simp only [Finset.mem_inter,Finset.mem_erase]
    exact ⟨fun he => ⟨fun hEq => hiZ (hEq ▸ he.2),he.1⟩,
      fun he => ⟨he.2,hRest (Finset.mem_erase.mpr he)⟩⟩
  refine ⟨t,ht,hzVertex,(edge_iff_card_common_activePlanes hSimple hx hzVertex).mpr ?_,hInter,?_⟩
  · rw [hInter,Finset.card_erase_of_mem hi,hCard]
    omega
  · intro r hr
    have hrJ := (mem_region_iff_inward a b s (x+r • v)).mp hr j
    change c j ≤ f j (x+r • v) at hrJ
    rw [map_add,map_smul,smul_eq_mul] at hrJ
    change r ≤ (f j x-c j)/(-f j v)
    apply (le_div_iff₀ (neg_pos.mpr hNeg)).mpr
    linarith

/-- If a point has a better linear objective than a vertex of a bounded
simple arrangement region, an edge from the vertex improves the objective. -/
theorem exists_improving_edge {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hP : bounded605 (region605 a b s))
    {x y : E605 d} (hx : vertex605 (region605 a b s) x) (hy : y ∈ region605 a b s)
    (L : E605 d →ₗ[ℝ] ℝ) (hImprove : L x < L y) :
    ∃ z, vertex605 (region605 a b s) z ∧ edge605 (region605 a b s) x z ∧ L x < L z := by
  obtain ⟨i,hi,v,hLv,hI,hOther⟩ := improving_coordinate_direction hSimple hx hy L hImprove
  obtain ⟨t,ht,hZ,hEdge,_,_⟩ := exists_edge_endpoint hSimple hP hx hi hI hOther
  refine ⟨x+t • v,hZ,hEdge,?_⟩
  rw [map_add,map_smul,smul_eq_mul]
  linarith [mul_pos ht hLv]

end ArrangementIncidence
