import ArrangementAffineCount
import ArrangementRecessionDirections

namespace ArrangementIncidence

@[simp] private theorem inwardOffset_zero {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    inwardOffset 0 s i = 0 := by
  cases h : s i <;> simp [inwardOffset, h]

private theorem mem_direction_patterns {d n : ℕ} (C : Set (E605 d)) (a : Forms605 d n)
    (s : Fin n → Bool) :
    s ∈ strictSignPatterns C a 0 ↔ ∃ x ∈ C, ∀ i, 0 < inwardForm a s i x := by
  classical
  simp only [strictSignPatterns, Finset.mem_filter, Finset.mem_univ, true_and, Set.Nonempty,
    strictSignRegion, Set.mem_ofPred_eq, inwardOffset_zero]

private theorem realizes_positive_direction_iff {d n : ℕ} (a : Forms605 d n)
    (F : E605 d →ₗ[ℝ] ℝ) (s : Fin n → Bool) :
    Fin.snoc s false ∈ strictSignPatterns Set.univ (Fin.snoc a F) 0 ↔
      s ∈ strictSignPatterns {x | F x = 1} a 0 := by
  rw [mem_direction_patterns, mem_direction_patterns]
  have hOld (x : E605 d) (i : Fin n) :
      inwardForm (Fin.snoc a F) (Fin.snoc s false) i.castSucc x = inwardForm a s i x := by
    simp [inwardForm]
  have hLast (x : E605 d) :
      inwardForm (Fin.snoc a F) (Fin.snoc s false) (Fin.last n) x = F x := by
    simp [inwardForm]
  constructor
  · rintro ⟨x, _, hx⟩
    have hPos : 0 < F x := by simpa only [hLast] using hx (Fin.last n)
    refine ⟨(F x)⁻¹ • x, ?_, fun i => ?_⟩
    · change F ((F x)⁻¹ • x) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hPos.ne']
    · rw [map_smul, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hPos) (by simpa only [hOld] using hx i.castSucc)
  · rintro ⟨x, hx, hSigns⟩
    refine ⟨x, Set.mem_univ _, fun i => ?_⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rw [hOld]
      exact hSigns j
    · rw [hLast]
      change F x = 1 at hx
      rw [hx]
      exact zero_lt_one

private theorem flip_direction_pattern {d n : ℕ} (a : Forms605 d n)
    {s : Fin n → Bool} (hs : s ∈ strictSignPatterns Set.univ a 0) :
    (fun i => !s i) ∈ strictSignPatterns Set.univ a 0 := by
  obtain ⟨x, _, hx⟩ := (mem_direction_patterns Set.univ a s).mp hs
  refine (mem_direction_patterns Set.univ a _).mpr ⟨-x, Set.mem_univ _, fun i => ?_⟩
  have h := hx i
  cases hi : s i <;> simpa [inwardForm, hi, map_neg] using h

/-- Count homogeneous sign patterns by taking an affine section on
one side of the last plane. The opposite side has the same count. -/
theorem card_strictSignPatterns_directions_snoc {d n : ℕ} (a : Forms605 d n)
    (F : E605 d →ₗ[ℝ] ℝ) :
    (strictSignPatterns Set.univ (Fin.snoc a F) 0).card =
      2 * (strictSignPatterns {x | F x = 1} a 0).card := by
  classical
  let S := strictSignPatterns Set.univ (Fin.snoc a F) 0
  let P := S.filter fun s => s (Fin.last n) = false
  let N := S.filter fun s => s (Fin.last n) ≠ false
  let R := strictSignPatterns {x | F x = 1} a 0
  have hPos : P.card = R.card := by
    refine Finset.card_bij' (fun s _ => prefixFinEntries s) (fun s _ => Fin.snoc s false)
      (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) (fun s _ => by simp)
    · obtain ⟨hs, hLast⟩ := Finset.mem_filter.mp hs
      exact (realizes_positive_direction_iff a F _).mp (by
        simpa only [← hLast, snoc_prefixFinEntries] using hs)
    · exact Finset.mem_filter.mpr ⟨(realizes_positive_direction_iff a F _).mpr hs, by simp⟩
    · have hLast := (Finset.mem_filter.mp hs).2
      rw [← hLast, snoc_prefixFinEntries]
  have hNeg : N.card = P.card := by
    refine Finset.card_bij' (fun s _ i => !s i) (fun s _ i => !s i)
      (fun s hs => ?_) (fun s hs => ?_) (fun s _ => by funext i; simp)
      (fun s _ => by funext i; simp)
    · obtain ⟨hs, hLast⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨flip_direction_pattern _ hs, by simpa using hLast⟩
    · obtain ⟨hs, hLast⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨flip_direction_pattern _ hs, by simp [hLast]⟩
  have hAll : P.card + N.card = S.card := Finset.card_filter_add_card_filter_not ..
  change S.card = 2 * R.card
  omega

/-- Counting the direction patterns of a simple arrangement with at
least as many planes as dimensions. -/
theorem card_strictSignPatterns_directions {d n : ℕ} {a : Forms605 (d + 1) (n + 1)}
    {b : Fin (n + 1) → ℝ} (hSimple : simple605 a b) (hd : d + 1 ≤ n + 1) :
    (strictSignPatterns Set.univ a 0).card =
      2 * (∑ k ∈ Finset.range (d + 1), n.choose k) := by
  classical
  let a₀ := prefixFinEntries a
  let F := a (Fin.last n)
  have ha : Fin.snoc a₀ F = a := snoc_prefixFinEntries a
  have hF : F ≠ 0 := hSimple.1 _
  have hPos := affineGeneralPosition_of_simple hSimple hd
  have hSolve : ∀ (T : Finset (Fin (n + 1))), T.card ≤ d + 1 →
      ∀ values : Fin (n + 1) → ℝ, ∃ x : E605 (d + 1),
        ∀ i ∈ T, (Fin.snoc a₀ F : Forms605 (d + 1) (n + 1)) i x = values i := by
    rw [ha]
    exact hPos.1
  have hNo (T : Finset (Fin (n + 1))) (hLast : Fin.last n ∈ T)
      (hT : T.card = (d + 1) + 1) :
      ¬ ∃ x : E605 (d + 1), ∀ i ∈ T,
        (Fin.snoc a₀ F : Forms605 (d + 1) (n + 1)) i x =
          (Fin.snoc 0 1 : Fin (n + 1) → ℝ) i := by
    rintro ⟨x, hx⟩
    let J := T.erase (Fin.last n)
    have hJ : J.card = d + 1 := by
      rw [Finset.card_erase_of_mem hLast, hT, Nat.add_sub_cancel]
    let e := activeEvaluationEquiv hSimple (fun _ => false) hJ
    have h0 : x = 0 := by
      apply e.injective
      funext i
      change a i x = a i 0
      rw [map_zero]
      have hj := Finset.mem_erase.mp i.property
      have hix := hx i hj.2
      rw [ha] at hix
      rcases Fin.eq_castSucc_or_eq_last (i : Fin (n + 1)) with ⟨j, hej⟩ | hej
      · rw [hej] at hix ⊢
        exact hix.trans (Fin.snoc_castSucc ..)
      · exact (hj.1 hej).elim
    simpa [h0] using hx (Fin.last n) hLast
  obtain ⟨p, hp, e, hSlice⟩ :=
    strictSignPatterns_eq_lowerDimensional_slice a₀ (0 : Fin n → ℝ) hF 1
  have hSection := affineGeneralPosition_slice_of_last hSolve hNo hp e
  have hCount := card_strictSignPatterns_directions_snoc a₀ F
  rw [ha, hSlice, card_strictSignPatterns_affine hSection] at hCount
  exact hCount

end ArrangementIncidence
