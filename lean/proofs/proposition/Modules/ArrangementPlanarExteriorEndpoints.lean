import ArrangementVertexIncidenceLower
import SweepBothCounts

namespace ArrangementIncidence

open SweepDirections SweepExposedSegment SweepLeftCount

theorem activePlanes_crossingPoint {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : CrossingIndex n) :
    activePlanes a b (crossingPoint hSimple T) = T.1 := by
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro k hk
    exact (mem_activePlanes a b _ _).mpr (crossingPoint_on_lines hSimple T k hk)
  · rw [T.2]
    exact card_activePlanes_le hSimple _

theorem crossingPoint_injective_from_active {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) : Function.Injective (crossingPoint hSimple) := by
  intro S T h
  apply Subtype.ext
  rw [← activePlanes_crossingPoint hSimple S, ← activePlanes_crossingPoint hSimple T, h]

private theorem eq_of_segments_with_shared_endpoint {d : ℕ} {p q r : E605 d}
    (hNe : q ≠ p) (he : segment ℝ p q = segment ℝ p r) : q = r := by
  have hQ : q ∈ segment ℝ p r := he ▸ right_mem_segment ℝ p q
  have hR : r ∈ segment ℝ p q := he.symm ▸ right_mem_segment ℝ p r
  rw [segment_eq_image'] at hQ hR
  obtain ⟨t, ht, hq⟩ := hQ
  obtain ⟨u, hu, hr⟩ := hR
  have h1 : t • (r - p) = q - p := by rw [← hq, add_sub_cancel_left]
  have h2 : u • (q - p) = r - p := by rw [← hr, add_sub_cancel_left]
  have hTU : t * u = 1 := by
    apply smul_left_injective ℝ (sub_ne_zero.mpr hNe)
    change (t * u) • (q - p) = (1 : ℝ) • (q - p)
    rw [one_smul, mul_smul, h2, h1]
  have ht1 : t = 1 :=
    le_antisymm ht.2 (hTU ▸ mul_le_of_le_one_right ht.1 hu.2)
  rw [ht1, one_smul] at h1
  simpa only [sub_add_cancel] using
    (congrArg (fun x : E605 d => x + p) h1).symm

theorem externalOn_other_endpoint {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {hSimple : simple605 a b} {s : Fin n → Bool} {edge : Fin n × Finset (CrossingIndex n)}
    (hExt : externalOn hSimple s edge) {P : CrossingIndex n} (hP : P ∈ edge.2) :
    ∃ Q : CrossingIndex n, Q ≠ P ∧ edge.2 = {P, Q} ∧ edge.1 ∈ P.1 ∧
      lineSection a b s edge.1 = segment ℝ (crossingPoint hSimple P) (crossingPoint hSimple Q) := by
  classical
  obtain ⟨_, T, U, hNe, hEnds, hT, hU, _, _, _, hSection⟩ := hExt
  have hSect :
      lineSection a b s edge.1 = segment ℝ (crossingPoint hSimple T) (crossingPoint hSimple U) := by
    rw [hSection, segment_eq_image]
    ext r
    constructor
    · rintro ⟨u, hu₀, hu₁, he⟩
      exact ⟨u, ⟨hu₀, hu₁⟩, he.symm⟩
    · rintro ⟨u, ⟨hu₀, hu₁⟩, he⟩
      exact ⟨u, hu₀, hu₁, he.symm⟩
  rw [hEnds] at hP
  rcases Finset.mem_insert.mp hP with hEq | hEq
  · subst P
    exact ⟨U, hNe.symm, hEnds, hT, hSect⟩
  · obtain rfl := Finset.mem_singleton.mp hEq
    exact ⟨T, hNe, hEnds.trans (Finset.pair_comm _ _), hU,
      hSect.trans (segment_symm ℝ _ _)⟩

/-- An exterior edge is determined by one endpoint, its support line,
and the unbounded chamber on that side. -/
theorem externalOn_at_endpoint_injective {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {hSimple : simple605 a b} {s : Fin n → Bool}
    {E E' : Fin n × Finset (CrossingIndex n)} {P : CrossingIndex n}
    (hE : externalOn hSimple s E) (hE' : externalOn hSimple s E')
    (hp : P ∈ E.2) (hp' : P ∈ E'.2) (hline : E.1 = E'.1) : E = E' := by
  obtain ⟨Q, hQ, he, _, hSec⟩ := externalOn_other_endpoint hE hp
  obtain ⟨R, _, he', _, hSec'⟩ := externalOn_other_endpoint hE' hp'
  rw [← hline] at hSec'
  have hQR := eq_of_segments_with_shared_endpoint
    (fun h => hQ (crossingPoint_injective_from_active hSimple h)) (hSec.symm.trans hSec')
  have hEq := crossingPoint_injective_from_active hSimple hQR
  exact Prod.ext hline (he.trans (hEq ▸ he').symm)

theorem externalOn_endpoint_unbounded_sign {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {hSimple : simple605 a b} {s : Fin n → Bool}
    {E : Fin n × Finset (CrossingIndex n)} {P : CrossingIndex n}
    (hExt : externalOn hSimple s E) (hp : P ∈ E.2) :
    s ∈ vertexChambers a b (crossingPoint hSimple P) ∧
      s ∉ cells605 a b ∧ flipSign s E.1 ∈ cells605 a b := by
  classical
  have ⟨Q, _, _, _, hSec⟩ := externalOn_other_endpoint hExt hp
  have hP : crossingPoint hSimple P ∈ lineSection a b s E.1 := by
    rw [hSec]
    exact left_mem_segment ℝ _ _
  have hx : crossingPoint hSimple P ∈ region605 a b s := hP.1
  have hCard : (activePlanes a b (crossingPoint hSimple P)).card = 2 :=
    (congrArg Finset.card (activePlanes_crossingPoint hSimple P)).trans P.2
  refine ⟨(mem_vertexChambers a b _ s).mpr
    ((vertex_iff_card_activePlanes hSimple s _).mpr ⟨hx, hCard⟩), ?_, ?_⟩
  · intro hS
    exact hExt.1 (Finset.mem_filter.mp hS).2.2
  · obtain ⟨_, _, _, _, _, _, _, hB, _, _, _⟩ := hExt
    exact hB

end ArrangementIncidence
