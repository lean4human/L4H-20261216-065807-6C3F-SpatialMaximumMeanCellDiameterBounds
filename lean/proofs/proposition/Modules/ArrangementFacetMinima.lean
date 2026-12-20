import ArrangementGenericObjective

namespace ArrangementIncidence

/-- At a minimum on a facet, every edge inside that facet goes up.
Conversely these local comparisons guarantee a minimum on the facet. -/
theorem facet_min_iff_neighbors {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hP : bounded605 (region605 a b s))
    (L : E605 d →ₗ[ℝ] ℝ)
    (hL : Function.Injective (fun p : RegionVertex (region605 a b s) => L p.1))
    (x : RegionVertex (region605 a b s)) (i : activePlanes a b x.1) :
    (∀ y : RegionVertex (region605 a b s), i.1 ∈ activePlanes a b y.1 → L x.1 ≤ L y.1) ↔
      (∀ j : activePlanes a b x.1, j ≠ i → L x.1 < L (neighborForActive hSimple hP x j).1) := by
  classical
  let P := region605 a b s
  let T := activePlanes a b x.1
  constructor
  · intro h j hj
    let y := neighborForActive hSimple hP x j
    have hBoth : i.1 ∈ T ∩ activePlanes a b y.1 := by
      rw [neighborForActive_inter]
      exact Finset.mem_erase.mpr ⟨fun he => hj (Subtype.ext he.symm),i.2⟩
    have hY := h y (Finset.mem_inter.mp hBoth).2
    have hNe : L x.1 ≠ L y.1 := fun he => (neighborForActive_adj hSimple hP x j).ne (hL he)
    exact lt_of_le_of_ne hY hNe
  · intro h y hy
    have hCard : T.card = d := ((vertex_iff_card_activePlanes hSimple s x.1).mp x.2).2
    let e := activeEvaluationEquiv hSimple s hCard
    let c (j : T) := e (y.1-x.1) j
    let v (j : T) := e.symm (Pi.single j 1)
    have hz (j : T) : L (v j) > 0 ∨ j = i := by
      by_cases he : j = i
      · exact Or.inr he
      · left
        have hAt (k : T) : inwardForm a s k (v j) = (Pi.single j 1 : T → ℝ) k := by
          change e (e.symm _) k = _
          rw [e.apply_symm_apply]
        have hOne : inwardForm a s j (v j) = 1 := by rw [hAt j]; simp
        have hOther (k : Fin n) (hk : k ∈ T) (hne : k ≠ j.1) :
            inwardForm a s k (v j) = 0 := by
          rw [hAt ⟨k,hk⟩]
          exact Pi.single_eq_of_ne (show (⟨k,hk⟩ : T) ≠ j from fun h => hne (congrArg Subtype.val h)) _
        obtain ⟨t,ht,hEnd,_,hInter,_⟩ := exists_edge_endpoint hSimple hP x.2 j.2 hOne hOther
        let q : RegionVertex P := ⟨x.1+t • v j,hEnd⟩
        have heq : q = neighborForActive hSimple hP x j := eq_neighborForActive_of_inter hSimple hP x q j hInter
        have hLt := h j he
        rw [← heq] at hLt
        change L x.1 < L (x.1+t • v j) at hLt
        rw [map_add,map_smul,smul_eq_mul] at hLt
        exact pos_of_mul_pos_right (show 0 < t*L (v j) by linarith) ht.le
    have hc (j : T) : 0 ≤ c j := by
      change 0 ≤ inwardForm a s j (y.1-x.1)
      have hX := (inward_tight_iff a b s x.1 j).mpr ((mem_activePlanes a b x.1 j).mp j.2)
      have hY := (mem_region_iff_inward a b s y.1).mp y.2.1 j
      rw [map_sub,hX]
      exact sub_nonneg.mpr hY
    have hci : c i = 0 := by
      change inwardForm a s i (y.1-x.1) = 0
      have hX := (inward_tight_iff a b s x.1 i).mpr ((mem_activePlanes a b x.1 i).mp i.2)
      have hY := (inward_tight_iff a b s y.1 i).mpr ((mem_activePlanes a b y.1 i).mp hy)
      rw [map_sub,hX,hY,sub_self]
    have hExpand : (∑ j : T, c j • v j) = y.1-x.1 := by
      apply e.injective
      funext k
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      change (∑ j : T, c j * e (e.symm (Pi.single j 1)) k) = c k
      simp only [e.apply_symm_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hne
        rw [Pi.single_eq_of_ne hne.symm,mul_zero]
      · simp
    have hSum : 0 ≤ ∑ j : T, c j * L (v j) := by
      apply Finset.sum_nonneg
      intro j _
      rcases hz j with hPos | rfl
      · exact mul_nonneg (hc j) hPos.le
      · rw [hci,zero_mul]
    have hEq := congrArg L hExpand
    simp only [map_sum,map_smul,map_sub,smul_eq_mul] at hEq
    linarith

end ArrangementIncidence
