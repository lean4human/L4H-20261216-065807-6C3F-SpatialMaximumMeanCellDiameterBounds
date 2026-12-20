import ArrangementLineEnds
import ArrangementVertexIncidenceSum

namespace ArrangementIncidence

/-- The active pairs at a vertex whose common line admits an escaping
direction preserving the signs of the planes missing the vertex. -/
noncomputable def escapingActivePairs {n : ℕ} (a : Forms605 3 n) (b : Fin n → ℝ)
    (p : E605 3) : Finset (Finset (Fin n)) := by
  classical
  exact ((activePlanes a b p).powersetCard 2).filter fun S =>
    ∃ v : E605 3, v ≠ 0 ∧ (∀ k ∈ S, a k v = 0) ∧
      ∀ k ∉ activePlanes a b p, (a k p - b k) * a k v > 0

private theorem activePlanes_lineIntersectionOfOffsets {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {S : Finset (Fin n)} (hS : S.card + 1 = d) {i : Fin n} (hi : i ∉ S) :
    activePlanes a b (lineIntersectionOfOffsets hSimple hS hi b) = insert i S := by
  classical
  have hCount : (insert i S).card = d := by rw [Finset.card_insert_of_notMem hi, hS]
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro k hk
    exact (mem_activePlanes a b _ _).mpr (lineIntersectionOfOffsets_apply hSimple hS hi hk b)
  · rw [hCount]
    exact card_activePlanes_le hSimple _

/-- Counting by supporting lines gives two escaping pair incidences per
line, at its two end crossings. -/
theorem sum_card_escapingActivePairs_ge {n : ℕ} {a : Forms605 3 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (hn : 3 < n) :
    2 * n.choose 2 ≤ ∑ p ∈ arrangementVertices hSimple, (escapingActivePairs a b p).card := by
  classical
  let A := (Finset.univ : Finset (Fin n)).powersetCard 2
  let V := arrangementVertices hSimple
  let r (p : E605 3) (S : Finset (Fin n)) := S ∈ escapingActivePairs a b p
  have hCardA : A.card = n.choose 2 := by simp [A, Finset.card_powersetCard]
  have hAbove (p : E605 3) : A.bipartiteAbove r p = escapingActivePairs a b p := by
    ext S
    rw [Finset.mem_bipartiteAbove]
    constructor
    · exact And.right
    · intro h
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, h⟩
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2
  have hBelow (S : Finset (Fin n)) (hS : S ∈ A) : 2 ≤ (V.bipartiteBelow r S).card := by
    have hc : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    have hd : S.card + 1 = 3 := by omega
    obtain ⟨i, j, hnij, v, hv, hZero, hLeft, hRight⟩ := exists_two_line_ends hSimple hd hn
    let p := lineIntersectionOfOffsets hSimple hd i.property b
    let q := lineIntersectionOfOffsets hSimple hd j.property b
    have hp : activePlanes a b p = insert i.1 S :=
      activePlanes_lineIntersectionOfOffsets hSimple hd i.property
    have hq : activePlanes a b q = insert j.1 S :=
      activePlanes_lineIntersectionOfOffsets hSimple hd j.property
    have hne : p ≠ q := by
      intro h
      rw [h, hq] at hp
      have hm : i.1 ∈ insert j.1 S := hp.symm ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hm with he | he
      · exact hnij (Subtype.ext he)
      · exact i.property he
    have hpV : p ∈ V := (mem_arrangementVertices_iff hSimple p).mpr (by
      rw [hp, Finset.card_insert_of_notMem i.property, hd])
    have hqV : q ∈ V := (mem_arrangementVertices_iff hSimple q).mpr (by
      rw [hq, Finset.card_insert_of_notMem j.property, hd])
    have hpR : r p S := by
      apply Finset.mem_filter.mpr
      rw [hp]
      refine ⟨Finset.mem_powersetCard.mpr ⟨fun k hk => Finset.mem_insert_of_mem hk, hc⟩,
        -v, neg_ne_zero.mpr hv, fun k hk => ?_, hLeft⟩
      rw [map_neg, hZero k hk, neg_zero]
    have hqR : r q S := by
      apply Finset.mem_filter.mpr
      rw [hq]
      exact ⟨Finset.mem_powersetCard.mpr ⟨fun k hk => Finset.mem_insert_of_mem hk, hc⟩,
        v, hv, hZero, hRight⟩
    have hSub : ({p, q} : Finset (E605 3)) ⊆ V.bipartiteBelow r S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨hpV, hpR⟩
      · obtain rfl := Finset.mem_singleton.mp hx
        exact Finset.mem_filter.mpr ⟨hqV, hqR⟩
    simpa [hne] using Finset.card_le_card hSub
  have hCount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r (s := V) (t := A)
  simp_rw [hAbove] at hCount
  change _ ≤ ∑ p ∈ V, (escapingActivePairs a b p).card
  rw [hCount, ← hCardA]
  calc
    _ = ∑ _S ∈ A, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum hBelow

end ArrangementIncidence
