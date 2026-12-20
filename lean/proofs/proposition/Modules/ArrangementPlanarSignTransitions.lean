import ArrangementPlanarExteriorEndpoints

namespace ArrangementIncidence

def flipGridSign (coord : Bool) (s : Bool × Bool) : Bool × Bool :=
  if coord then (s.1, !s.2) else (!s.1, s.2)

def planarSignTransitions (escaped : (Bool × Bool) → Bool) :
    Finset (Bool × (Bool × Bool)) :=
  Finset.univ.filter fun x =>
    escaped x.2 = true ∧ escaped (flipGridSign x.1 x.2) = false

private def gridTable (a b c d : Bool) : Bool × Bool → Bool
  | (false, false) => a
  | (false, true) => b
  | (true, false) => c
  | (true, true) => d

private theorem alternating_grid_table :
    ∀ a b c d : Bool, 2 < (planarSignTransitions (gridTable a b c d)).card →
      ∃ s : Bool × Bool, gridTable a b c d s = true ∧ gridTable a b c d (!s.1, !s.2) = true ∧
        (Finset.univ.filter fun x => gridTable a b c d x = true).card < 3 := by
  unfold planarSignTransitions flipGridSign
  decide

private theorem alternating_of_many_planar_transitions (escaped : (Bool × Bool) → Bool)
    (h : 2 < (planarSignTransitions escaped).card) :
    ∃ s : Bool × Bool, escaped s = true ∧ escaped (!s.1, !s.2) = true ∧
      (Finset.univ.filter fun x => escaped x = true).card < 3 := by
  have he : escaped = gridTable (escaped (false, false)) (escaped (false, true))
      (escaped (true, false)) (escaped (true, true)) := by
    funext p
    obtain ⟨a, b⟩ := p
    cases a <;> cases b <;> rfl
  exact he ▸ alternating_grid_table _ _ _ _ (he ▸ h)

def gridPattern (s : Bool × Bool) : Fin 2 → Bool := ![s.1, s.2]

theorem gridPattern_inverse (s : Fin 2 → Bool) : gridPattern (s 0, s 1) = s := by
  funext i
  fin_cases i <;> rfl

theorem gridPattern_injective : Function.Injective gridPattern := by
  intro s t h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

private theorem mem_strict_directions {C : Set (E605 2)} (L : Forms605 2 2)
    (s : Fin 2 → Bool) :
    s ∈ strictSignPatterns C L 0 ↔ ∃ v ∈ C,
      ∀ i, if s i then L i v < 0 else 0 < L i v := by
  classical
  unfold strictSignPatterns
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  change (∃ v ∈ C, ∀ i, inwardOffset 0 s i < inwardForm L s i v) ↔ _
  have h (v : E605 2) (i : Fin 2) :
      inwardOffset 0 s i < inwardForm L s i v ↔ (if s i then L i v < 0 else 0 < L i v) := by
    cases hi : s i <;> simp [inwardOffset, inwardForm, hi]
  simp_rw [h]

private theorem opposite_sign_patterns_force_three {C : Set (E605 2)}
    (hOpen : IsOpen C) (hConvex : Convex ℝ C) (L : Forms605 2 2)
    (hSurj : ∀ y : Fin 2 → ℝ, ∃ x : E605 2, ∀ i, L i x = y i)
    {s : Fin 2 → Bool} (hs : s ∈ strictSignPatterns C L 0)
    (hneg : (fun i => !s i) ∈ strictSignPatterns C L 0) :
    3 ≤ (strictSignPatterns C L 0).card := by
  classical
  obtain ⟨x, hx, hX⟩ := (mem_strict_directions L s).mp hs
  obtain ⟨y, hy, hY⟩ := (mem_strict_directions L _).mp hneg
  have hZero (i : Fin 2) : ∃ z ∈ C, L i z = 0 := by
    have hOrder := (hConvex.linear_image (L i)).ordConnected
    have hxi := hX i
    have hyi := hY i
    cases he : s i
    · simp only [he, Bool.false_eq_true, ite_false] at hxi
      simp only [he, Bool.not_false, ite_true] at hyi
      exact hOrder.out ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ ⟨hyi.le, hxi.le⟩
    · simp only [he, ite_true] at hxi
      simp only [he, Bool.not_true, Bool.false_eq_true, ite_false] at hyi
      exact hOrder.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨hxi.le, hyi.le⟩
  rw [card_strictSignPatterns_eq_card_feasibleIntersections hOpen hConvex hSurj]
  let three : Finset (Fin 2 → Bool) := {![false, false], ![true, false], ![false, true]}
  have hCard : three.card = 3 := by decide
  rw [← hCard]
  apply Finset.card_le_card
  intro f hf
  change f ∈ ({![false, false], ![true, false], ![false, true]} : Finset (Fin 2 → Bool)) at hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  apply (mem_feasibleIntersectionPatterns C L 0 f).mpr
  rcases hf with rfl | rfl | rfl
  · exact ⟨x, hx, fun i hi => by fin_cases i <;> simp at hi⟩
  · obtain ⟨z, hz, h⟩ := hZero 0
    refine ⟨z, hz, fun i hi => ?_⟩
    fin_cases i
    · exact h
    · simp at hi
  · obtain ⟨z, hz, h⟩ := hZero 1
    refine ⟨z, hz, fun i hi => ?_⟩
    fin_cases i
    · simp at hi
    · exact h

noncomputable def planarEscapeGrid (C : Set (E605 2)) (L : Forms605 2 2)
    (s : Bool × Bool) : Bool := by
  classical
  exact decide (gridPattern s ∈ strictSignPatterns C L 0)

@[simp] theorem planarEscapeGrid_eq_true {C : Set (E605 2)} {L : Forms605 2 2}
    {s : Bool × Bool} : planarEscapeGrid C L s = true ↔
      gridPattern s ∈ strictSignPatterns C L 0 := by
  classical
  simp [planarEscapeGrid]

theorem card_planar_direction_transitions_le_two {C : Set (E605 2)} (hOpen : IsOpen C)
    (hConvex : Convex ℝ C) (L : Forms605 2 2)
    (hSurj : ∀ y : Fin 2 → ℝ, ∃ x : E605 2, ∀ i, L i x = y i) :
    (planarSignTransitions (planarEscapeGrid C L)).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨s, hs, hneg, hCard⟩ := alternating_of_many_planar_transitions _ h
  have he : gridPattern (!s.1, !s.2) = fun i => !gridPattern s i := by
    funext i
    fin_cases i <;> rfl
  have hN := planarEscapeGrid_eq_true.mp hneg
  rw [he] at hN
  have hThree := opposite_sign_patterns_force_three hOpen hConvex L hSurj
    (planarEscapeGrid_eq_true.mp hs) hN
  let active := Finset.univ.filter fun r : Bool × Bool =>
    planarEscapeGrid C L r = true
  have hEq : active.image gridPattern = strictSignPatterns C L 0 := by
    ext p
    rw [Finset.mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact planarEscapeGrid_eq_true.mp (Finset.mem_filter.mp hr).2
    · intro hp
      exact ⟨(p 0, p 1), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, planarEscapeGrid_eq_true.mpr (gridPattern_inverse p ▸ hp)⟩,
        gridPattern_inverse p⟩
  have hB : active.card < 3 := hCard
  rw [← Finset.card_image_of_injective active gridPattern_injective, hEq] at hB
  exact (not_lt_of_ge hThree) hB

end ArrangementIncidence
