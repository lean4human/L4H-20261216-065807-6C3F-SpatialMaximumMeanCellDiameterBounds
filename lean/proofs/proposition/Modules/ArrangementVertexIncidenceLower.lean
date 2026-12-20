import ArrangementVertexDirectionsCount
import ArrangementLineIncidences
import ArrangementFacetIncidences

namespace ArrangementIncidence

/-- The active planes on which a strict escaping direction is feasible. -/
noncomputable def escapingActivePlanes {n : ℕ} (a : Forms605 3 n) (b : Fin n → ℝ)
    (p : E605 3) : Finset (Fin n) := by
  classical
  exact (activePlanes a b p).filter fun i => ∃ v ∈ vertexEscapeCone a b p, a i v = 0

private theorem card_unbounded_vertex_chambers_ge_pairs_add_planes
    {n : ℕ} {a : Forms605 3 n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    (hn : 3 < n) {p : E605 3} (hCard : (activePlanes a b p).card = 3) :
    (escapingActivePairs a b p).card + (escapingActivePlanes a b p).card ≤
      ((vertexChambers a b p).filter fun s => s ∉ cells605 a b).card := by
  classical
  let T := activePlanes a b p
  let e := (Finset.equivFinOfCardEq hCard).symm
  let C := vertexEscapeCone a b p
  let L : Forms605 3 3 := fun i => a (e i)
  let P := escapingActivePairs a b p
  let Q := escapingActivePlanes a b p
  let A := P ∪ Q.image ({·} : Fin n → Finset (Fin n))
  let code (S : Finset (Fin n)) (i : Fin 3) := decide ((e i).1 ∈ S)
  have hDisj : Disjoint P (Q.image ({·} : Fin n → Finset (Fin n))) := by
    refine Finset.disjoint_left.mpr (fun S hP hQ => ?_)
    have h := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).2
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hQ
    simp at h
  have hCardA : A.card = P.card + Q.card := by
    rw [Finset.card_union_of_disjoint hDisj,
      Finset.card_image_of_injective _ Finset.singleton_injective]
  have hFeasible (S : Finset (Fin n)) (hS : S ∈ A) :
      S ⊆ T ∧ ∃ v ∈ C, ∀ k ∈ S, a k v = 0 := by
    rcases Finset.mem_union.mp hS with hP | hQ
    · obtain ⟨hsub, ⟨v, _, hv, hdir⟩⟩ := Finset.mem_filter.mp hP
      exact ⟨(Finset.mem_powersetCard.mp hsub).1, v, hdir, hv⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨hT, v, hv, hEq⟩ := Finset.mem_filter.mp hk
      exact ⟨Finset.singleton_subset_iff.mpr hT, v, hv,
        fun j hj => (Finset.mem_singleton.mp hj).symm ▸ hEq⟩
  have hInj : Set.InjOn code A := by
    intro S hS R hR he
    apply Finset.Subset.antisymm
    all_goals
      intro k hk
      first
      | have hT := (hFeasible S hS).1 hk
        let i := e.symm ⟨k, hT⟩
        have hi : (e i).1 = k := congrArg Subtype.val (e.apply_symm_apply ⟨k, hT⟩)
        have hcode := congrFun he i
        change decide ((e i).1 ∈ S) = decide ((e i).1 ∈ R) at hcode
        rw [hi, decide_eq_true hk] at hcode
        exact of_decide_eq_true hcode.symm
      | have hT := (hFeasible R hR).1 hk
        let i := e.symm ⟨k, hT⟩
        have hi : (e i).1 = k := congrArg Subtype.val (e.apply_symm_apply ⟨k, hT⟩)
        have hcode := congrFun he i
        change decide ((e i).1 ∈ S) = decide ((e i).1 ∈ R) at hcode
        rw [hi, decide_eq_true hk] at hcode
        exact of_decide_eq_true hcode
  have hSub : A.image code ⊆ feasibleIntersectionPatterns C L 0 := by
    intro s hs
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨_, v, hv, hZero⟩ := hFeasible S hS
    refine (mem_feasibleIntersectionPatterns C L 0 _).mpr ⟨v, hv, fun i hi => ?_⟩
    exact hZero (e i) (of_decide_eq_true hi)
  have h := Finset.card_le_card hSub
  rw [Finset.card_image_iff.mpr hInj, hCardA] at h
  rw [card_unbounded_vertex_chambers_eq_feasible_intersections hSimple (by omega) (by omega) hCard]
  exact h

/-- Summing the vertex count leaves separate incidence counts for active
planes and their pairwise intersection lines. -/
theorem unboundedVertexIncidences_ge_pairs_add_planes
    {n : ℕ} {a : Forms605 3 n} {b : Fin n → ℝ} (hSimple : simple605 a b) (hn : 3 < n) :
    2 * n.choose 2 +
      (∑ p ∈ arrangementVertices hSimple, (escapingActivePlanes a b p).card) ≤
      unboundedVertexIncidences hSimple := by
  have hPairs := sum_card_escapingActivePairs_ge hSimple hn
  refine (Nat.add_le_add_right hPairs _).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun p hp => card_unbounded_vertex_chambers_ge_pairs_add_planes
    hSimple hn ((mem_arrangementVertices_iff hSimple p).mp hp))

end ArrangementIncidence
