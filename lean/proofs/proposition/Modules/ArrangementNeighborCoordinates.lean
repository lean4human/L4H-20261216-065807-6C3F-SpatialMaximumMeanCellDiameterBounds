import ArrangementDistanceLayers

namespace ArrangementIncidence

/-- The unique edge that leaves a simple vertex through one active
inequality keeps all its other active planes fixed. -/
theorem existsUnique_released_neighbor {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hP : bounded605 (region605 a b s))
    (x : RegionVertex (region605 a b s)) {i : Fin n} (hi : i ∈ activePlanes a b x.1) :
    ∃! y : RegionVertex (region605 a b s),
      activePlanes a b x.1 ∩ activePlanes a b y.1 = (activePlanes a b x.1).erase i := by
  classical
  let P := region605 a b s
  let T := activePlanes a b x.1
  have hCard : T.card = d := ((vertex_iff_card_activePlanes hSimple s x.1).mp x.2).2
  have hD : 0 < d := by
    have h := Finset.card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
    omega
  let e := activeEvaluationEquiv hSimple s hCard
  let I : T := ⟨i,hi⟩
  let v := e.symm (Pi.single I 1)
  have hAt (j : T) : inwardForm a s j v = (Pi.single I 1 : T → ℝ) j := by
    change e (e.symm _) j = _
    rw [e.apply_symm_apply]
  have hI : inwardForm a s i v = 1 := by rw [hAt I]; simp
  have hOther (j : Fin n) (hj : j ∈ T) (hne : j ≠ i) : inwardForm a s j v = 0 := by
    rw [hAt ⟨j,hj⟩]
    exact Pi.single_eq_of_ne (show (⟨j,hj⟩ : T) ≠ I from fun h => hne (congrArg Subtype.val h)) _
  obtain ⟨t,ht,hZ,_,hInter,hLimit⟩ := exists_edge_endpoint hSimple hP x.2 hi hI hOther
  let z : RegionVertex P := ⟨x.1+t • v,hZ⟩
  refine ⟨z,hInter,fun y hy => ?_⟩
  have hInactive : i ∉ activePlanes a b y.1 := by
    intro h
    have hBoth : i ∈ activePlanes a b x.1 ∩ activePlanes a b y.1 := Finset.mem_inter.mpr ⟨hi,h⟩
    rw [hy] at hBoth
    exact (Finset.mem_erase.mp hBoth).1 rfl
  have hxI : inwardForm a s i x.1 = inwardOffset b s i :=
    (inward_tight_iff a b s x.1 i).mpr ((mem_activePlanes a b x.1 i).mp hi)
  let r := inwardForm a s i (y.1-x.1)
  have hr : 0 < r := by
    change 0 < inwardForm a s i (y.1-x.1)
    rw [map_sub,hxI]
    apply sub_pos.mpr
    apply lt_of_le_of_ne ((mem_region_iff_inward a b s y.1).mp y.2.1 i)
    intro he
    exact hInactive ((mem_activePlanes a b y.1 i).mpr ((inward_tight_iff a b s y.1 i).mp he.symm))
  have hLine : y.1 = x.1+r • v := by
    have hDir : y.1-x.1 = r • v := by
      apply e.injective
      funext j
      simp only [map_smul,Pi.smul_apply,smul_eq_mul]
      change inwardForm a s j (y.1-x.1) = r * inwardForm a s j v
      by_cases hj : j.1=i
      · rw [hj,hI,mul_one]
      · have hjY : j.1 ∈ activePlanes a b y.1 := by
          have hBoth : j.1 ∈ T.erase i := Finset.mem_erase.mpr ⟨hj,j.2⟩
          rw [← hy] at hBoth
          exact (Finset.mem_inter.mp hBoth).2
        have hxJ := (inward_tight_iff a b s x.1 j).mpr ((mem_activePlanes a b x.1 j).mp j.2)
        have hyJ := (inward_tight_iff a b s y.1 j).mpr ((mem_activePlanes a b y.1 j).mp hjY)
        rw [map_sub,hxJ,hyJ,sub_self,hOther _ j.2 hj,mul_zero]
    calc
      y.1 = x.1+(y.1-x.1) := by module
      _ = x.1+r • v := by rw [hDir]
  have hyP : x.1+r • v ∈ P := hLine ▸ y.2.1
  have hrLe := hLimit r hyP
  have hPair : edge605 P x.1 y.1 :=
    (edge_iff_card_common_activePlanes hSimple x.2 y.2).mpr (by
      rw [hy,Finset.card_erase_of_mem hi,hCard]
      omega)
  obtain ⟨_,L,hL,_,hSegment⟩ := hPair
  rw [hLine,map_add,map_smul,smul_eq_mul] at hL
  have hvL : L v = 0 := (mul_eq_zero.mp (show r*L v=0 by linarith)).resolve_left hr.ne'
  have hzL : L z.1 = L x.1 := by
    change L (x.1+t • v) = _
    rw [map_add,map_smul,hvL,smul_zero,add_zero]
  obtain ⟨k,_,hk,hOnLine⟩ := hSegment z.1 z.2.1 hzL
  rw [hLine] at hOnLine
  have he := congrArg (inwardForm a s i) hOnLine
  change inwardForm a s i (x.1+t • v) = _ at he
  simp only [map_add,map_smul,smul_eq_mul,hI,mul_one] at he
  have hTle : t ≤ r := by
    have hKr := mul_le_mul_of_nonneg_right hk hr.le
    linarith
  have hEq : r = t := le_antisymm hrLe hTle
  exact Subtype.ext (hLine.trans (by rw [hEq]))

end ArrangementIncidence
