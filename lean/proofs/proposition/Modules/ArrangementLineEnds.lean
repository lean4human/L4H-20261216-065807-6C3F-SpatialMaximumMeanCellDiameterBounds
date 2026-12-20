import ArrangementLineOffsets

namespace ArrangementIncidence

/-- The two end crossings on the intersection line of d-1 planes
supply two directions preserving every strict sign off their active planes. -/
theorem exists_two_line_ends {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {S : Finset (Fin n)} (hS : S.card + 1 = d)
    (hn : d < n) :
    ∃ i j : {i : Fin n // i ∉ S}, i ≠ j ∧ ∃ v : E605 d,
      v ≠ 0 ∧ (∀ k ∈ S, a k v = 0) ∧
      (∀ k ∉ insert i.1 S,
        (a k (lineIntersectionOfOffsets hSimple hS i.property b) - b k) * a k (-v) > 0) ∧
      (∀ k ∉ insert j.1 S,
        (a k (lineIntersectionOfOffsets hSimple hS j.property b) - b k) * a k v > 0) := by
  classical
  let I := {i : Fin n // i ∉ S}
  let _ : Fintype I := Fintype.ofFinite _
  have hCount : Fintype.card I = n - S.card := by
    have h := Fintype.card_subtype_compl (p := fun i : Fin n => i ∈ S)
    simpa only [I, Fintype.card_fin, Fintype.card_coe] using h
  have hTwo : 2 ≤ Fintype.card I := by omega
  have hI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let i₀ : I := Classical.choice hI
  have hFull (i : I) : (insert i.1 S).card = d := by
    rw [Finset.card_insert_of_notMem i.property, hS]
  let e := activeEvaluationEquiv hSimple (fun _ => false) (hFull i₀)
  let v := e.symm (Pi.single ⟨i₀.1, Finset.mem_insert_self _ _⟩ 1)
  have hV (k : Fin n) (hk : k ∈ insert i₀.1 S) :
      a k v = if k = i₀.1 then 1 else 0 := by
    have he := congrFun (e.apply_symm_apply (Pi.single ⟨i₀.1, Finset.mem_insert_self _ _⟩ 1))
      (⟨k, hk⟩ : ↥(insert i₀.1 S))
    change e v ⟨k, hk⟩ = _ at he
    have he' : e v ⟨k, hk⟩ = a k v := rfl
    rw [he'] at he
    by_cases h : k = i₀.1
    · have hh : (⟨k, hk⟩ : ↥(insert i₀.1 S)) = ⟨i₀.1, Finset.mem_insert_self _ _⟩ :=
        Subtype.ext h
      simpa only [h, hh, Pi.single_eq_same, ite_true] using he
    · have hh : (⟨k, hk⟩ : ↥(insert i₀.1 S)) ≠ ⟨i₀.1, Finset.mem_insert_self _ _⟩ :=
        fun h' => h (congrArg Subtype.val h')
      simpa only [Pi.single_eq_of_ne hh, h, ite_false] using he
  have hOne : a i₀.1 v = 1 := by simpa using hV i₀.1 (Finset.mem_insert_self _ _)
  have hZero (k : Fin n) (hk : k ∈ S) : a k v = 0 := by
    simpa only [ne_of_mem_of_not_mem hk i₀.property, ite_false] using
      hV k (Finset.mem_insert_of_mem hk)
  have hNe : v ≠ 0 := by
    intro he
    simp only [he, map_zero, zero_ne_one] at hOne
  have hDirection (k : I) : a k.1 v ≠ 0 := by
    intro he
    apply hNe
    apply eq_zero_of_zero_full_tuple hSimple (hFull k)
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact he
    · exact hZero r hr
  let p (i : I) := lineIntersectionOfOffsets hSimple hS i.property b
  let level (i : I) := a i₀.1 (p i)
  have hPoint (i : I) (k : Fin n) (hk : k ∈ insert i.1 S) : a k (p i) = b k :=
    lineIntersectionOfOffsets_apply hSimple hS i.property hk b
  have hDelta (i j : I) : p j - p i = (level j - level i) • v := by
    apply sub_eq_zero.mp
    apply eq_zero_of_zero_full_tuple hSimple (hFull i₀)
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · simp only [level, map_sub, map_smul, smul_eq_mul, hOne, mul_one, sub_self]
    · simp only [map_sub, map_smul, smul_eq_mul, hZero r hr, mul_zero,
        hPoint i r (Finset.mem_insert_of_mem hr), hPoint j r (Finset.mem_insert_of_mem hr), sub_self]
  have hInj : Function.Injective level := by
    intro i j he
    by_contra hNe'
    have hSame := hDelta i j
    rw [← he, sub_self, zero_smul] at hSame
    have hp := sub_eq_zero.mp hSame
    have hJo : j.1 ∉ insert i.1 S := by
      simp [j.property, show j.1 ≠ i.1 from fun h => hNe' (Subtype.ext h.symm)]
    apply hSimple.2.2 (insert j.1 (insert i.1 S))
      (by rw [Finset.card_insert_of_notMem hJo, hFull i])
    refine ⟨p i, fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hr
    · rw [← hp]
      exact hPoint j _ (Finset.mem_insert_self _ _)
    · exact hPoint i r hr
  have hUniv : (Finset.univ : Finset I).Nonempty := Finset.univ_nonempty
  obtain ⟨i, _, hMin⟩ := Finset.exists_min_image Finset.univ level hUniv
  obtain ⟨j, _, hMax⟩ := Finset.exists_max_image Finset.univ level hUniv
  have hDifferent : i ≠ j := by
    intro he
    have hSingle : ∀ k : I, k = i := fun k =>
      hInj (le_antisymm (he ▸ hMax k (Finset.mem_univ k)) (hMin k (Finset.mem_univ k)))
    have hCard : Fintype.card I ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun k l => (hSingle k).trans (hSingle l).symm⟩
    omega
  have hRelation (r : I) (k : Fin n) (hk : k ∉ insert r.1 S) :
      let k' : I := ⟨k, fun hm => hk (Finset.mem_insert_of_mem hm)⟩
      a k (p r) - b k = (level r - level k') * a k v := by
    intro k'
    have he := congrArg (a k) (hDelta k' r)
    simp only [map_sub, map_smul, smul_eq_mul] at he
    rwa [hPoint k' k (Finset.mem_insert_self _ _)] at he
  refine ⟨i, j, hDifferent, v, hNe, hZero, ?_, ?_⟩
  · intro k hk
    let k' : I := ⟨k, fun hm => hk (Finset.mem_insert_of_mem hm)⟩
    have hL : level i < level k' := lt_of_le_of_ne (hMin k' (Finset.mem_univ _))
      (fun he => hk (hInj he ▸ Finset.mem_insert_self _ _))
    change 0 < (a k (p i) - b k) * a k (-v)
    rw [hRelation i k hk, map_neg]
    change 0 < ((level i - level k') * a k v) * -a k v
    have hSq : 0 < a k v * a k v := mul_self_pos.mpr (hDirection k')
    nlinarith [mul_pos (sub_pos.mpr hL) hSq]
  · intro k hk
    let k' : I := ⟨k, fun hm => hk (Finset.mem_insert_of_mem hm)⟩
    have hL : level k' < level j := lt_of_le_of_ne (hMax k' (Finset.mem_univ _))
      (fun he => hk ((hInj he).symm ▸ Finset.mem_insert_self _ _))
    change 0 < (a k (p j) - b k) * a k v
    rw [hRelation j k hk]
    change 0 < ((level j - level k') * a k v) * a k v
    rw [mul_assoc]
    exact mul_pos (sub_pos.mpr hL) (mul_self_pos.mpr (hDirection k'))

end ArrangementIncidence
