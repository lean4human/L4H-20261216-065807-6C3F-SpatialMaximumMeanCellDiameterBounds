import ArrangementPlanarSignTransitions
import SweepOppositePairs

namespace ArrangementIncidence

open SweepDirections SweepExposedSegment SweepLeftCount SweepGapSigns

theorem external_edges_at_vertex_le_two {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (hn : 2 ≤ n) (P : CrossingIndex n) :
    ((externalEdges hSimple).filter fun E => P ∈ E.2).card ≤ 2 := by
  classical
  let p := crossingPoint hSimple P
  have hCard : (activePlanes a b p).card = 2 := by
    rw [activePlanes_crossingPoint hSimple P, P.2]
  let e := (Finset.equivFinOfCardEq hCard).symm
  let L : Forms605 2 2 := fun i => a (e i)
  let C := vertexEscapeCone a b p
  let escaped := planarEscapeGrid C L
  let D := (externalEdges hSimple).filter fun E => P ∈ E.2
  have hExists (E : D) : ∃ s, externalOn hSimple s E.1 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp E.property).1).2
  let s (E : D) : Fin n → Bool := Classical.choose (hExists E)
  have hExt (E : D) : externalOn hSimple (s E) E.1 := Classical.choose_spec (hExists E)
  have hEnd (E : D) : P ∈ E.1.2 := (Finset.mem_filter.mp E.property).2
  have hAct (E : D) : E.1.1 ∈ activePlanes a b p := by
    rw [activePlanes_crossingPoint hSimple P]
    obtain ⟨_, _, _, hA, _⟩ := externalOn_other_endpoint (hExt E) (hEnd E)
    exact hA
  let k (E : D) : Fin 2 := e.symm ⟨E.1.1, hAct E⟩
  have hSupport (E : D) : (e (k E)).1 = E.1.1 :=
    congrArg Subtype.val (e.apply_symm_apply _)
  let restrict (f : Fin n → Bool) : Fin 2 → Bool := fun i => f (e i)
  let coords (f : Fin n → Bool) : Bool × Bool := (restrict f 0, restrict f 1)
  let index (j : Fin 2) : Bool := decide (j = 1)
  have hIdx : Function.Injective index := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  have hGrid (f : Fin n → Bool) : gridPattern (coords f) = restrict f :=
    gridPattern_inverse _
  have hFlip (E : D) :
      flipGridSign (index (k E)) (coords (s E)) = coords (flipSign (s E) E.1.1) := by
    have he := hSupport E
    revert he
    generalize k E = j
    intro he
    fin_cases j
    · rw [← he]
      have hn : (e 1).1 ≠ (e 0).1 := fun h =>
        (by decide : (1 : Fin 2) ≠ 0) (e.injective (Subtype.ext h))
      simp [flipGridSign, index, coords, restrict, flipSign, hn]
    · rw [← he]
      have hn : (e 0).1 ≠ (e 1).1 := fun h =>
        (by decide : (0 : Fin 2) ≠ 1) (e.injective (Subtype.ext h))
      simp [flipGridSign, index, coords, restrict, flipSign, hn]
  have hLabel (E : D) : (index (k E), coords (s E)) ∈ planarSignTransitions escaped := by
    obtain ⟨hS, hU, hB⟩ := externalOn_endpoint_unbounded_sign (hExt E) (hEnd E)
    have hx : p ∈ region605 a b (s E) := ((mem_vertexChambers a b p _).mp hS).1
    let t := flipSign (s E) E.1.1
    have ht : p ∈ region605 a b t := by
      intro i
      by_cases hi : i = E.1.1
      · subst i
        have he := (mem_activePlanes a b p _).mp (hAct E)
        simp [he]
      · have h := hx i
        simpa only [t, flipSign, Function.update_of_ne hi] using h
    have hT := (mem_vertexChambers a b p t).mpr
      ((vertex_iff_card_activePlanes hSimple t p).mpr ⟨ht, hCard⟩)
    have hEsc : escaped (coords (s E)) = true := by
      apply planarEscapeGrid_eq_true.mpr
      rw [hGrid]
      exact (incident_unbounded_iff_restricted_escape_pattern hSimple hn (by omega) e hS).mp hU
    have hBound : escaped (coords t) = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      have hp := planarEscapeGrid_eq_true.mp he
      rw [hGrid] at hp
      exact (incident_unbounded_iff_restricted_escape_pattern hSimple hn (by omega) e hT).mpr hp hB
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEsc, hFlip E ▸ hBound⟩
  let f (E : D) : planarSignTransitions escaped := ⟨(index (k E), coords (s E)), hLabel E⟩
  have hInj : Function.Injective f := by
    intro E E' hf
    have he : (index (k E), coords (s E)) = (index (k E'), coords (s E')) :=
      congrArg Subtype.val hf
    have hk := hIdx (congrArg Prod.fst he)
    have hSupport' : E.1.1 = E'.1.1 := by rw [← hSupport E, ← hSupport E', hk]
    have hR := congrArg gridPattern (congrArg Prod.snd he)
    rw [hGrid, hGrid] at hR
    obtain ⟨hs, _, _⟩ := externalOn_endpoint_unbounded_sign (hExt E) (hEnd E)
    obtain ⟨hs', _, _⟩ := externalOn_endpoint_unbounded_sign (hExt E') (hEnd E')
    have hS : s E = s E' := by
      funext i
      by_cases hi : i ∈ activePlanes a b p
      · let j := e.symm ⟨i, hi⟩
        have hj := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
        have h := congrFun hR j
        change s E (e j) = s E' (e j) at h
        rwa [hj] at h
      · rw [vertex_sign_off_active ((mem_vertexChambers a b p _).mp hs).1 hi,
          vertex_sign_off_active ((mem_vertexChambers a b p _).mp hs').1 hi]
    apply Subtype.ext
    exact externalOn_at_endpoint_injective (hExt E) (hS.symm ▸ hExt E') (hEnd E) (hEnd E') hSupport'
  have hBound := card_planar_direction_transitions_le_two
    (isOpen_vertexEscapeCone a b p) (convex_vertexEscapeCone a b p) L
    (active_normals_surjective hSimple hCard e)
  have h := Fintype.card_le_of_injective f hInj
  rw [Fintype.card_coe, Fintype.card_coe] at h
  exact h.trans hBound

/-- Planar crossing indices whose off-crossing signs have escape. -/
noncomputable def escapingPlanarCrossings {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) : Finset (CrossingIndex n) := by
  classical
  exact Finset.univ.filter fun P => (vertexEscapeCone a b (crossingPoint hSimple P)).Nonempty

@[simp] theorem mem_escapingPlanarCrossings {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (P : CrossingIndex n) :
    P ∈ escapingPlanarCrossings hSimple ↔
      (vertexEscapeCone a b (crossingPoint hSimple P)).Nonempty := by
  classical
  simp [escapingPlanarCrossings]

private theorem exterior_edges_ge_for_line_count {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (hn : 4 ≤ n) :
    2 * (n - 1) ≤ (externalEdges hSimple).card := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ g => exact SweepOppositePairs.exterior_edges_ge_twice_lines_sub_one (by omega) hSimple

/-- At least twice the number of lines minus two planar crossings have
an escaping direction in an arrangement of at least four lines. -/
theorem card_escapingPlanarCrossings_ge {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (hn : 4 ≤ n) :
    2 * (n - 1) ≤ (escapingPlanarCrossings hSimple).card := by
  classical
  let V := escapingPlanarCrossings hSimple
  let E := externalEdges hSimple
  let rel (P : CrossingIndex n) (e : Fin n × Finset (CrossingIndex n)) := P ∈ e.2
  have hEnds (edge : Fin n × Finset (CrossingIndex n)) (he : edge ∈ E) :
      edge.2.card = 2 ∧ edge.2 ⊆ V := by
    obtain ⟨s, hs⟩ := (Finset.mem_filter.mp he).2
    constructor
    · obtain ⟨_, P, Q, hne, heq, _, _, _, _, _, _⟩ := hs
      simp [heq, hne]
    · intro P hp
      obtain ⟨hV, hU, _⟩ := externalOn_endpoint_unbounded_sign hs hp
      obtain ⟨v, hv⟩ := (incident_chamber_unbounded_iff_exists_strict_recession
        hSimple (by omega) (by omega) hV).mp hU
      have hp' := ((mem_vertexChambers a b _ _).mp hV).1
      refine (mem_escapingPlanarCrossings hSimple P).mpr ⟨v, fun i hi => ?_⟩
      exact (direction_sign_iff hi (vertex_sign_off_active hp' hi)).mp (hv i)
  have hB (edge : Fin n × Finset (CrossingIndex n)) (he : edge ∈ E) :
      (V.bipartiteBelow rel edge).card = 2 := by
    have eq : V.bipartiteBelow rel edge = edge.2 := by
      ext P
      rw [Finset.mem_bipartiteBelow]
      exact ⟨And.right, fun h => ⟨(hEnds edge he).2 h, h⟩⟩
    rw [eq, (hEnds edge he).1]
  have hA (P : CrossingIndex n) : (E.bipartiteAbove rel P).card ≤ 2 :=
    external_edges_at_vertex_le_two hSimple (by omega) P
  have hDouble := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel (s := V) (t := E)
  have hUpper := Finset.sum_le_sum (s := V) (fun P _ => hA P)
  rw [hDouble, Finset.sum_congr rfl hB] at hUpper
  simp only [Finset.sum_const, Nat.nsmul_eq_mul] at hUpper
  have hExt : 2 * (n - 1) ≤ E.card := exterior_edges_ge_for_line_count hSimple hn
  change 2 * (n - 1) ≤ V.card
  omega

end ArrangementIncidence
