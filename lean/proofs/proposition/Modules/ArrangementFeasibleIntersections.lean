import ArrangementCutCount

namespace ArrangementIncidence

/-- A Boolean vector selects a subfamily of planes whose common
intersection meets the given set. -/
noncomputable def feasibleIntersectionPatterns {d n : ℕ} (C : Set (E605 d))
    (a : Forms605 d n) (b : Fin n → ℝ) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun s => ∃ x ∈ C, ∀ i, s i = true → a i x = b i

@[simp] theorem mem_feasibleIntersectionPatterns {d n : ℕ} (C : Set (E605 d))
    (a : Forms605 d n) (b : Fin n → ℝ) (s : Fin n → Bool) :
    s ∈ feasibleIntersectionPatterns C a b ↔ ∃ x ∈ C, ∀ i, s i = true → a i x = b i := by
  classical
  simp [feasibleIntersectionPatterns]

private theorem card_feasibleIntersectionPatterns_snoc {d n : ℕ} (C : Set (E605 d))
    (a : Forms605 d n) (b : Fin n → ℝ) (F : E605 d →ₗ[ℝ] ℝ) (level : ℝ) :
    (feasibleIntersectionPatterns C (Fin.snoc a F) (Fin.snoc b level)).card =
      (feasibleIntersectionPatterns C a b).card +
        (feasibleIntersectionPatterns (C ∩ {x | F x = level}) a b).card := by
  classical
  let S := feasibleIntersectionPatterns C (Fin.snoc a F) (Fin.snoc b level)
  let Q (side : Bool) := S.filter fun s => s (Fin.last n) = side
  have hPartition : (Q false).card + (Q true).card = S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (fun s => s (Fin.last n) = false)
    simpa only [Q, Bool.not_eq_false] using h
  have hFibre (side : Bool) :
      (Q side).card =
      (feasibleIntersectionPatterns (if side then C ∩ {x | F x = level} else C) a b).card := by
    have hSnoc (s : Fin n → Bool) :
        Fin.snoc s side ∈ S ↔
          s ∈ feasibleIntersectionPatterns (if side then C ∩ {x | F x = level} else C) a b := by
      simp only [S, mem_feasibleIntersectionPatterns]
      constructor
      · rintro ⟨x, hx, h⟩
        refine ⟨x, ?_, fun i hi => ?_⟩
        · cases hside : side with
          | false => simpa only [Bool.false_eq_true, ite_false] using hx
          | true =>
            exact ⟨hx, show F x = level by simpa using h (Fin.last n) (by simp [hside])⟩
        · simpa only [Fin.snoc_castSucc] using h i.castSucc (by simpa only [Fin.snoc_castSucc] using hi)
      · rintro ⟨x, hx, h⟩
        refine ⟨x, ?_, fun i hi => ?_⟩
        · cases side <;> simp_all
        · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · simpa only [Fin.snoc_castSucc] using h j (by simpa only [Fin.snoc_castSucc] using hi)
          · have he : side = true := by simpa using hi
            subst side
            simpa using hx.2
    refine Finset.card_bij' (fun s _ => prefixFinEntries s) (fun s _ => Fin.snoc s side)
      (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) (fun s _ => by simp)
    · obtain ⟨hS, hSide⟩ := Finset.mem_filter.mp hs
      exact (hSnoc _).mp (by simpa only [← hSide, snoc_prefixFinEntries] using hS)
    · exact Finset.mem_filter.mpr ⟨(hSnoc s).mpr hs, by simp⟩
    · have he := (Finset.mem_filter.mp hs).2
      rw [← he, snoc_prefixFinEntries]
  rw [hFibre false, hFibre true] at hPartition
  simpa only [Bool.false_eq_true, ite_false, ite_true] using hPartition.symm

private theorem feasibleIntersectionPatterns_slice_pullback {d n : ℕ}
    (C : Set (E605 (d + 1))) (a : Forms605 (d + 1) n) (b : Fin n → ℝ)
    {F : E605 (d + 1) →ₗ[ℝ] ℝ} {level : ℝ} {p : E605 (d + 1)} (hp : F p = level)
    (e : E605 d ≃ₗ[ℝ] F.ker) :
    feasibleIntersectionPatterns (C ∩ {x | F x = level}) a b =
      feasibleIntersectionPatterns {z | p + (e z : E605 (d + 1)) ∈ C}
        (fun i => (a i).comp (F.ker.subtype.comp e.toLinearMap)) (fun i => b i - a i p) := by
  ext s
  simp only [mem_feasibleIntersectionPatterns, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hx, hF⟩, h⟩
    let w : F.ker := ⟨x - p, LinearMap.mem_ker.mpr (by rw [map_sub, hF, hp, sub_self])⟩
    refine ⟨e.symm w, ?_, fun i hi => ?_⟩
    · rw [e.apply_symm_apply]
      change p + (x - p) ∈ C
      rwa [add_comm p (x - p), sub_add_cancel]
    · change a i (e (e.symm w) : E605 (d + 1)) = b i - a i p
      rw [e.apply_symm_apply]
      change a i (x - p) = _
      rw [map_sub, h i hi]
  · rintro ⟨z, hz, h⟩
    refine ⟨p + (e z : E605 (d + 1)), ⟨hz, ?_⟩, fun i hi => ?_⟩
    · rw [map_add, hp, LinearMap.mem_ker.mp (e z).property, add_zero]
    · have he := h i hi
      change a i (e z : E605 (d + 1)) = b i - a i p at he
      rw [map_add, he, add_sub_cancel]

/-- Independent cuts of an open convex set have as many strict sign
patterns as subfamilies whose intersection meets the set. -/
theorem card_strictSignPatterns_eq_card_feasibleIntersections {d n : ℕ}
    {C : Set (E605 d)} (hOpen : IsOpen C) (hConvex : Convex ℝ C)
    {a : Forms605 d n} {b : Fin n → ℝ}
    (hIndependent : ∀ values : Fin n → ℝ, ∃ x : E605 d, ∀ i, a i x = values i) :
    (strictSignPatterns C a b).card = (feasibleIntersectionPatterns C a b).card := by
  classical
  induction n generalizing d with
  | zero =>
    congr 1
    ext s
    simp [strictSignPatterns, strictSignRegion, Set.Nonempty]
    by_cases h : ∃ x, x ∈ C
    · simp only [h, ite_true, iff_true, Finset.mem_singleton]
      exact Subsingleton.elim _ _
    · simp [h]
  | succ n ih =>
    cases d with
    | zero =>
      obtain ⟨x, hx⟩ := hIndependent (fun _ => 1)
      have hx0 : x = 0 := Subsingleton.elim _ _
      simpa only [hx0, map_zero, zero_ne_one] using hx (Fin.last n)
    | succ d =>
      let a₀ := prefixFinEntries a
      let b₀ := prefixFinEntries b
      let F := a (Fin.last n)
      let level := b (Fin.last n)
      have ha : Fin.snoc a₀ F = a := snoc_prefixFinEntries a
      have hb : Fin.snoc b₀ level = b := snoc_prefixFinEntries b
      have hF : F ≠ 0 := by
        intro he
        obtain ⟨x, hx⟩ := hIndependent (fun _ => 1)
        have hxF := hx (Fin.last n)
        change F x = 1 at hxF
        simp only [he, LinearMap.zero_apply, zero_ne_one] at hxF
      obtain ⟨p, hp, ⟨e⟩⟩ := exists_slice_coordinates hF level
      let L := F.ker.subtype.comp e.toLinearMap
      let C' : Set (E605 d) := {z | p + L z ∈ C}
      have hOpen' : IsOpen C' :=
        hOpen.preimage (continuous_const.add L.continuous_of_finiteDimensional)
      have hConvex' : Convex ℝ C' :=
        hConvex.affine_preimage (AffineMap.const ℝ (E605 d) p + L.toAffineMap)
      have hOld (v : Fin n → ℝ) : ∃ x : E605 (d + 1), ∀ i, a₀ i x = v i := by
        obtain ⟨x, hx⟩ := hIndependent (Fin.snoc v level)
        exact ⟨x, fun i => by simpa only [a₀, prefixFinEntries, Fin.snoc_castSucc] using hx i.castSucc⟩
      have hNew (v : Fin n → ℝ) :
          ∃ z : E605 d, ∀ i, ((a₀ i).comp L) z = v i := by
        obtain ⟨x, hx⟩ := hIndependent (Fin.snoc (fun i => v i + a₀ i p) level)
        have hxF : F x = level := by simpa only [F, Fin.snoc_last] using hx (Fin.last n)
        let w : F.ker := ⟨x - p, LinearMap.mem_ker.mpr (by rw [map_sub, hxF, hp, sub_self])⟩
        refine ⟨e.symm w, fun i => ?_⟩
        change a₀ i (e (e.symm w) : E605 (d + 1)) = v i
        rw [e.apply_symm_apply]
        change a₀ i (x - p) = v i
        have he : a₀ i x = v i + a₀ i p := by
          simpa only [a₀, prefixFinEntries, Fin.snoc_castSucc] using hx i.castSucc
        rw [map_sub, he, add_sub_cancel_right]
      rw [← ha, ← hb, card_strictSignPatterns_snoc hOpen hConvex a₀ b₀ hF,
        card_feasibleIntersectionPatterns_snoc, ih hOpen hConvex hOld,
        strictSignPatterns_slice_pullback C a₀ b₀ hp e,
        feasibleIntersectionPatterns_slice_pullback C a₀ b₀ hp e]
      congr 1
      exact ih hOpen' hConvex' hNew

end ArrangementIncidence
