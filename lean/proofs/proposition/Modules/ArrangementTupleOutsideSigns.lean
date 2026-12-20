import ArrangementClearTuples
import ArrangementTupleSimplex

namespace ArrangementIncidence

theorem tupleVertex_off_outside_plane {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    (T : ConcurrenceTuple d n) (i : T.1) {k : Fin n} (hk : k ∉ T.1) :
    a k (tupleVertex hSimple T i) ≠ b k := by
  classical
  intro he
  have hCard : (T.1.erase i).card = d := by
    rw [Finset.card_erase_of_mem i.property, T.2, Nat.add_sub_cancel]
  have hK : k ∉ T.1.erase i := fun h => hk (Finset.mem_of_mem_erase h)
  apply hSimple.2.2 (insert k (T.1.erase i)) (by rw [Finset.card_insert_of_notMem hK, hCard])
  refine ⟨tupleVertex hSimple T i, fun j hj => ?_⟩
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact he
  · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hj
    exact tupleVertex_on_plane hSimple T (j := ⟨j, hm⟩) (fun h => hne (congrArg Subtype.val h).symm)

private theorem outside_plane_does_not_separate_tuple_vertices {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} {hSimple : simple605 a b}
    {T : ConcurrenceTuple d n} (hClear : tupleEdgesClear hSimple T)
    {k : Fin n} (hk : k ∉ T.1) (i j : T.1) :
    ¬ (a k (tupleVertex hSimple T i) < b k ∧ b k < a k (tupleVertex hSimple T j)) := by
  classical
  rintro ⟨hI, hJ⟩
  have hne : i ≠ j := by
    intro h
    subst j
    exact (hI.trans hJ).false
  have hij : i.1 ≠ j.1 := fun h => hne (Subtype.ext h)
  let S := (T.1.erase i).erase j
  have hErase : j.1 ∈ T.1.erase i := Finset.mem_erase.mpr ⟨hij.symm, j.property⟩
  have hS : S.card + 1 = d := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem hErase, Finset.card_erase_of_mem i.property, T.2,
      Nat.add_sub_cancel]
    have hTwo : 2 ≤ T.1.card := by
      have hSub : ({i.1, j.1} : Finset (Fin n)) ⊆ T.1 := by
        intro m hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact i.property
        · simpa only [Finset.mem_singleton.mp hm] using j.property
      simpa [hij] using Finset.card_le_card hSub
    omega
  have hi : i.1 ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hj : j.1 ∉ S := Finset.notMem_erase _ _
  have hkS : k ∉ S := fun h => hk (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hInsertJ : insert j.1 S = T.1.erase i := Finset.insert_erase hErase
  have hInsertI : insert i.1 S = T.1.erase j := by
    change insert i.1 ((T.1.erase i).erase j) = T.1.erase j
    have hSwap : (T.1.erase i).erase j = (T.1.erase j).erase i := by
      ext r
      simp only [Finset.mem_erase]
      tauto
    rw [hSwap]
    exact Finset.insert_erase (Finset.mem_erase.mpr ⟨hij, i.property⟩)
  have hTuple : tupleFromLine hS hj hi hij = T := by
    apply Subtype.ext
    change insert i.1 (insert j.1 S) = T.1
    rw [hInsertJ, Finset.insert_erase i.property]
  have hp : tupleVertex hSimple T i = lineIntersectionOfOffsets hSimple hS hj b := by
    apply eq_lineIntersectionOfOffsets_of_matches hSimple hS hj
    intro r hr
    rw [hInsertJ] at hr
    obtain ⟨hne', hm⟩ := Finset.mem_erase.mp hr
    exact tupleVertex_on_plane hSimple T (j := ⟨r, hm⟩) (fun h => hne' (congrArg Subtype.val h).symm)
  have hq : tupleVertex hSimple T j = lineIntersectionOfOffsets hSimple hS hi b := by
    apply eq_lineIntersectionOfOffsets_of_matches hSimple hS hi
    intro r hr
    rw [hInsertI] at hr
    obtain ⟨hne', hm⟩ := Finset.mem_erase.mp hr
    exact tupleVertex_on_plane hSimple T (j := ⟨r, hm⟩) (fun h => hne' (congrArg Subtype.val h).symm)
  let p := tupleVertex hSimple T i
  let q := tupleVertex hSimple T j
  let t := (b k - a k p) / (a k q - a k p)
  have hDenom : 0 < a k q - a k p := sub_pos.mpr (hI.trans hJ)
  have ht : 0 < t := div_pos (sub_pos.mpr hI) hDenom
  have htOne : t < 1 := (div_lt_one hDenom).mpr (by dsimp [p, q]; linarith)
  have hProd : t * (a k q - a k p) = b k - a k p := div_mul_cancel₀ _ hDenom.ne'
  let x := (1 - t) • p + t • q
  have hMatch : ∀ r ∈ insert k S, a r x = b r := by
    intro r hr
    simp only [x, map_add, map_smul, smul_eq_mul]
    rcases Finset.mem_insert.mp hr with rfl | hr
    · linarith [hProd]
    · have hP := lineIntersectionOfOffsets_apply hSimple hS hj (Finset.mem_insert_of_mem hr) b
      have hQ := lineIntersectionOfOffsets_apply hSimple hS hi (Finset.mem_insert_of_mem hr) b
      rw [← hp] at hP
      rw [← hq] at hQ
      change a r p = b r at hP
      change a r q = b r at hQ
      rw [hP, hQ]
      ring
  have hX := eq_lineIntersectionOfOffsets_of_matches hSimple hS hkS hMatch
  apply hClear S hS hj hi hkS hij hTuple hk
  rw [← hp, ← hq, ← hX]
  exact ⟨1 - t, t, sub_pos.mpr htOne, ht, by ring, rfl⟩

/-- An outside plane has the same strict sign at all vertices of a clear tuple. -/
theorem outside_plane_sign_constant {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} {hSimple : simple605 a b}
    {T : ConcurrenceTuple d n} (hClear : tupleEdgesClear hSimple T)
    {k : Fin n} (hk : k ∉ T.1) (i j : T.1) :
    a k (tupleVertex hSimple T i) < b k ↔ a k (tupleVertex hSimple T j) < b k := by
  have direction (r s : T.1) (hr : a k (tupleVertex hSimple T r) < b k) :
      a k (tupleVertex hSimple T s) < b k := by
    apply lt_of_le_of_ne _ (tupleVertex_off_outside_plane hSimple T s hk)
    apply le_of_not_gt
    intro hs
    exact outside_plane_does_not_separate_tuple_vertices hClear hk r s ⟨hr, hs⟩
  exact ⟨direction i j, direction j i⟩

end ArrangementIncidence
