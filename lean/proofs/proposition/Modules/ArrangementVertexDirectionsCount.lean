import ArrangementFeasibleIntersections
import ArrangementRecessionDirections

namespace ArrangementIncidence

/-- The directions that preserve the strict signs of the planes missing a vertex. -/
def vertexEscapeCone {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ) (p : E605 d) :
    Set (E605 d) :=
  {v | ∀ i ∉ activePlanes a b p, 0 < (a i p - b i) * a i v}

private theorem vertexEscapeCone_eq_inter {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ)
    (p : E605 d) :
    vertexEscapeCone a b p =
      ⋂ i : Fin n, {v | i ∉ activePlanes a b p → 0 < (a i p - b i) * a i v} := by
  ext v
  simp [vertexEscapeCone]

theorem isOpen_vertexEscapeCone {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ)
    (p : E605 d) : IsOpen (vertexEscapeCone a b p) := by
  classical
  rw [vertexEscapeCone_eq_inter]
  apply isOpen_iInter_of_finite
  intro i
  by_cases hi : i ∈ activePlanes a b p
  · simp [hi]
  · simpa [hi] using isOpen_lt (f := fun _ : E605 d => (0 : ℝ)) continuous_const
      (continuous_const.mul (a i).continuous_of_finiteDimensional :
        Continuous (fun v => (a i p - b i) * a i v))

theorem convex_vertexEscapeCone {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ)
    (p : E605 d) : Convex ℝ (vertexEscapeCone a b p) := by
  classical
  rw [vertexEscapeCone_eq_inter]
  apply convex_iInter
  intro i
  by_cases hi : i ∈ activePlanes a b p
  · simpa [hi] using (convex_univ : Convex ℝ (Set.univ : Set (E605 d)))
  · simpa [hi, LinearMap.smul_apply, smul_eq_mul] using
      convex_halfSpace_gt (((a i p - b i) • a i).isLinear) 0

theorem vertex_sign_off_active {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    {p : E605 d} {s : Fin n → Bool} (hp : p ∈ region605 a b s)
    {k : Fin n} (hk : k ∉ activePlanes a b p) : s k = decide (a k p < b k) := by
  have hNe : a k p ≠ b k := fun he => hk ((mem_activePlanes a b p k).mpr he)
  have h := hp k
  cases hs : s k with
  | false =>
    simp only [hs, Bool.false_eq_true, ite_false] at h
    simp [not_lt_of_ge h]
  | true =>
    simp only [hs, ite_true] at h
    simp [lt_of_le_of_ne h hNe]

theorem direction_sign_iff {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    {p v : E605 d} {s : Fin n → Bool} {k : Fin n}
    (hk : k ∉ activePlanes a b p) (hS : s k = decide (a k p < b k)) :
    0 < inwardForm a s k v ↔ 0 < (a k p - b k) * a k v := by
  have hNe : a k p ≠ b k := fun he => hk ((mem_activePlanes a b p k).mpr he)
  by_cases hlt : a k p < b k
  · have hSign : s k = true := by simpa [hlt] using hS
    simp only [inwardForm, hSign, ite_true, LinearMap.neg_apply, Left.neg_pos_iff]
    rw [mul_pos_iff]
    have hneg := sub_neg.mpr hlt
    exact ⟨fun h => Or.inr ⟨hneg, h⟩, fun h => h.elim (fun h => (hneg.not_gt h.1).elim) And.right⟩
  · have hSign : s k = false := by simpa [hlt] using hS
    simp only [inwardForm, hSign, Bool.false_eq_true, ite_false]
    rw [mul_pos_iff]
    have hpos := sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt hlt) hNe.symm)
    exact ⟨fun h => Or.inl ⟨hpos, h⟩, fun h => h.elim And.right (fun h => (hpos.not_gt h.1).elim)⟩

theorem incident_unbounded_iff_restricted_escape_pattern
    {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    (hd : d ≤ n) (hn : 0 < n) {p : E605 d}
    (e : Fin d ≃ ↥(activePlanes a b p)) {s : Fin n → Bool}
    (hs : s ∈ vertexChambers a b p) :
    s ∉ cells605 a b ↔ (fun i => s (e i)) ∈
      strictSignPatterns (vertexEscapeCone a b p) (fun i => a (e i)) 0 := by
  classical
  let L : Forms605 d d := fun i => a (e i)
  let C := vertexEscapeCone a b p
  let restrict (s : Fin n → Bool) : Fin d → Bool := fun i => s (e i)
  have hp := (mem_vertexChambers a b p s).mp hs
  rw [incident_chamber_unbounded_iff_exists_strict_recession hSimple hd hn hs]
  have hQ : restrict s ∈ strictSignPatterns C L 0 ↔
      (strictSignRegion C L 0 (restrict s)).Nonempty := by
    unfold strictSignPatterns
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  change _ ↔ restrict s ∈ strictSignPatterns C L 0
  rw [hQ]
  change (∃ v : E605 d, ∀ i, 0 < inwardForm a s i v) ↔
    ∃ v ∈ C, ∀ i, inwardOffset 0 (restrict s) i < inwardForm L (restrict s) i v
  have hLocal (v : E605 d) (i : Fin d) :
      inwardOffset 0 (restrict s) i < inwardForm L (restrict s) i v ↔
        0 < inwardForm a s (e i) v := by
    cases hi : s (e i) <;> simp [inwardOffset, inwardForm, restrict, L, hi]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, fun k hk => ?_, fun i => (hLocal v i).mpr (hv (e i))⟩
    exact (direction_sign_iff hk (vertex_sign_off_active hp.1 hk)).mp (hv k)
  · rintro ⟨v, hv, h⟩
    refine ⟨v, fun k => ?_⟩
    by_cases hk : k ∈ activePlanes a b p
    · let i := e.symm ⟨k, hk⟩
      have he : (e i).1 = k := congrArg Subtype.val (e.apply_symm_apply ⟨k, hk⟩)
      have hi := (hLocal v i).mp (h i)
      rwa [he] at hi
    · exact (direction_sign_iff hk (vertex_sign_off_active hp.1 hk)).mpr (hv k hk)

theorem active_normals_surjective {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {p : E605 d} (hCard : (activePlanes a b p).card = d)
    (e : Fin d ≃ ↥(activePlanes a b p)) :
    ∀ values : Fin d → ℝ, ∃ x : E605 d, ∀ i, a (e i) x = values i := by
  intro values
  let ev := activeEvaluationEquiv hSimple (fun _ => false) hCard
  let x := ev.symm (fun j => values (e.symm j))
  refine ⟨x, fun i => ?_⟩
  have h := congrFun (ev.apply_symm_apply (fun j => values (e.symm j))) (e i)
  simpa only [ev, x, activeEvaluationEquiv_apply, inwardForm, Bool.false_eq_true,
    ite_false, e.symm_apply_apply] using h

/-- The incident unbounded chambers are counted by the feasible
intersections of the active direction planes inside the escape cone. -/
theorem card_unbounded_vertex_chambers_eq_feasible_intersections
    {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    (hd : d ≤ n) (hn : 0 < n) {p : E605 d} (hCard : (activePlanes a b p).card = d) :
    let e := (Finset.equivFinOfCardEq hCard).symm
    ((vertexChambers a b p).filter fun s => s ∉ cells605 a b).card =
      (feasibleIntersectionPatterns (vertexEscapeCone a b p) (fun i => a (e i)) 0).card := by
  classical
  let T := activePlanes a b p
  let e := (Finset.equivFinOfCardEq hCard).symm
  let L : Forms605 d d := fun i => a (e i)
  let C := vertexEscapeCone a b p
  let U := (vertexChambers a b p).filter fun s => s ∉ cells605 a b
  let Q := strictSignPatterns C L (0 : Fin d → ℝ)
  let restrict (s : Fin n → Bool) : Fin d → Bool := fun i => s (e i)
  let extend (s : Fin d → Bool) (k : Fin n) :=
    if hk : k ∈ T then s (e.symm ⟨k, hk⟩) else decide (a k p < b k)
  have hExtOn (s : Fin d → Bool) (i : Fin d) : extend s (e i) = s i := by
    have hi : (e i).1 ∈ T := (e i).property
    unfold extend
    rw [dite_eq_left hi]
    simp only [e.symm_apply_apply]
  have hExtOff (s : Fin d → Bool) {k : Fin n} (hk : k ∉ T) :
      extend s k = decide (a k p < b k) := by simp [extend, hk]
  have hRestrict (s : Fin n → Bool) (hs : s ∈ vertexChambers a b p) :
      s ∈ U ↔ restrict s ∈ Q := by
    rw [show s ∈ U ↔ s ∉ cells605 a b from by simp [U, hs]]
    exact incident_unbounded_iff_restricted_escape_pattern hSimple hd hn e hs
  have hCardQ : U.card = Q.card := by
    refine Finset.card_bij' (fun s _ => restrict s) (fun s _ => extend s)
      (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) (fun s _ => funext (hExtOn s))
    · exact (hRestrict s (Finset.mem_filter.mp hs).1).mp hs
    · have hp : p ∈ region605 a b (extend s) := by
        intro k
        by_cases hk : k ∈ T
        · have h := (mem_activePlanes a b p k).mp hk
          simp [h]
        · rw [hExtOff s hk]
          by_cases h : a k p < b k
          · simp [h, h.le]
          · simp [h, le_of_not_gt h]
      have hV := (mem_vertexChambers a b p _).mpr
        ((vertex_iff_card_activePlanes hSimple _ p).mpr ⟨hp, hCard⟩)
      apply (hRestrict _ hV).mpr
      have he : restrict (extend s) = s := funext (hExtOn s)
      rwa [he]
    · have hp := ((mem_vertexChambers a b p s).mp (Finset.mem_filter.mp hs).1).1
      funext k
      by_cases hk : k ∈ T
      · have he : (e (e.symm ⟨k, hk⟩)).1 = k :=
          congrArg Subtype.val (e.apply_symm_apply ⟨k, hk⟩)
        simp only [extend, dite_eq_left hk, restrict, he]
      · rw [hExtOff _ hk, vertex_sign_off_active hp hk]
  change U.card = (feasibleIntersectionPatterns C L 0).card
  rw [hCardQ]
  exact card_strictSignPatterns_eq_card_feasibleIntersections
    (isOpen_vertexEscapeCone a b p) (convex_vertexEscapeCone a b p)
    (active_normals_surjective hSimple hCard e)

end ArrangementIncidence
