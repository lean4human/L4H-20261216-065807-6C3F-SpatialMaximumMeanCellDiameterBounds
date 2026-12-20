import ArrangementAffinePosition

namespace ArrangementIncidence

private theorem card_strictSignPatterns_dim_zero {n : ℕ} {a : Forms605 0 n}
    {b : Fin n → ℝ} (hPosition : affineGeneralPosition a b) :
    (strictSignPatterns Set.univ a b).card = 1 := by
  classical
  let t (i : Fin n) := decide (0 < b i)
  have hB (i : Fin n) : b i ≠ 0 := by
    intro he
    exact hPosition.2 {i} (by simp) ⟨0, fun j hj => by
      obtain rfl := Finset.mem_singleton.mp hj
      rw [map_zero, he]⟩
  have hT : strictSignPatterns Set.univ a b = {t} := by
    ext s
    simp only [strictSignPatterns, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨x, _, hs⟩
      have hX : x = 0 := Subsingleton.elim _ _
      subst x
      funext i
      have h := hs i
      cases he : s i with
      | false =>
        simp only [inwardForm, inwardOffset, he, Bool.false_eq_true, ite_false, map_zero] at h
        simp [t, not_lt_of_ge h.le]
      | true =>
        simp only [inwardForm, inwardOffset, he, ite_true, map_zero, neg_lt_zero] at h
        simp [t, h]
    · rintro rfl
      refine ⟨0, Set.mem_univ _, fun i => ?_⟩
      by_cases hi : 0 < b i
      · have hSign : t i = true := by simp [t, hi]
        simp only [inwardForm, inwardOffset, hSign, ite_true, map_zero, neg_lt_zero]
        exact hi
      · have hn : b i < 0 := lt_of_le_of_ne (le_of_not_gt hi) (hB i)
        have hSign : t i = false := by simp [t, hi]
        simp only [inwardForm, inwardOffset, hSign, Bool.false_eq_true, ite_false, map_zero]
        exact hn
  rw [hT, Finset.card_singleton]

private theorem partial_choose_sum_succ (n d : ℕ) :
    (∑ k ∈ Finset.range (d + 2), (n + 1).choose k) =
      (∑ k ∈ Finset.range (d + 2), n.choose k) +
        (∑ k ∈ Finset.range (d + 1), n.choose k) := by
  rw [Finset.sum_range_succ' (fun k => (n + 1).choose k),
    Finset.sum_range_succ' (fun k => n.choose k) (d + 1)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ', Finset.sum_add_distrib]
  ac_rfl

/-- The total number of strict sign vectors of an affine arrangement in
general position is the sum of the binomial coefficients through dimension d. -/
theorem card_strictSignPatterns_affine {d n : ℕ} {a : Forms605 d n}
    {b : Fin n → ℝ} (hPosition : affineGeneralPosition a b) :
    (strictSignPatterns Set.univ a b).card = ∑ k ∈ Finset.range (d + 1), n.choose k := by
  classical
  induction n generalizing d with
  | zero =>
    have hAll : strictSignPatterns Set.univ a b = Finset.univ := by
      ext s
      simp only [strictSignPatterns, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro ⟨0, Set.mem_univ _, fun i => i.elim0⟩
    rw [hAll, Finset.card_univ, Finset.sum_range_succ']
    simp [Nat.choose_zero_succ]
  | succ n ih =>
    cases d with
    | zero => simpa using card_strictSignPatterns_dim_zero hPosition
    | succ d =>
      let a₀ := prefixFinEntries a
      let b₀ := prefixFinEntries b
      let F := a (Fin.last n)
      let level := b (Fin.last n)
      have ha : Fin.snoc a₀ F = a := snoc_prefixFinEntries a
      have hb : Fin.snoc b₀ level = b := snoc_prefixFinEntries b
      have hSnoc : affineGeneralPosition (Fin.snoc a₀ F) (Fin.snoc b₀ level) := by
        rw [ha, hb]
        exact hPosition
      have hF := affineGeneralPosition_last_ne_zero hSnoc
      have hC := card_strictSignPatterns_snoc isOpen_univ (convex_univ : Convex ℝ (Set.univ :
        Set (E605 (d + 1)))) a₀ b₀ hF level
      rw [ha, hb, Set.univ_inter] at hC
      obtain ⟨p, hp, e, hSlice⟩ := strictSignPatterns_eq_lowerDimensional_slice a₀ b₀ hF level
      rw [hSlice, ih (affineGeneralPosition_prefix hSnoc),
        ih (affineGeneralPosition_slice hSnoc hp e)] at hC
      rw [hC, partial_choose_sum_succ]

end ArrangementIncidence
