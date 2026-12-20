import ArrangementDirectionCount

namespace ArrangementIncidence

private theorem mem_strictSignPatterns {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ)
    (s : Fin n → Bool) :
    s ∈ strictSignPatterns Set.univ a b ↔ ∃ x : E605 d, ∀ i,
      inwardOffset b s i < inwardForm a s i x := by
  classical
  simp [strictSignPatterns, strictSignRegion, Set.Nonempty]

private theorem exists_affine_sign_point_of_direction {d n : ℕ}
    (a : Forms605 d n) (b : Fin n → ℝ) (s : Fin n → Bool)
    {v : E605 d} (hv : ∀ i, 0 < inwardForm a s i v) :
    s ∈ strictSignPatterns Set.univ a b := by
  classical
  let r (i : Fin n) := (|inwardOffset b s i| + 1) / inwardForm a s i v
  let t := ∑ i, r i
  refine (mem_strictSignPatterns a b s).mpr ⟨t • v, fun i => ?_⟩
  have hR : r i ≤ t :=
    Finset.single_le_sum (f := r) (fun j _ => div_nonneg (by positivity) (hv j).le)
      (Finset.mem_univ i)
  have hMul := (div_le_iff₀ (hv i)).mp hR
  rw [map_smul, smul_eq_mul]
  linarith [le_abs_self (inwardOffset b s i)]

private theorem mem_cells_iff_strict_and_bounded {d n : ℕ}
    (a : Forms605 d n) (b : Fin n → ℝ) (s : Fin n → Bool) :
    s ∈ cells605 a b ↔ s ∈ strictSignPatterns Set.univ a b ∧ bounded605 (region605 a b s) := by
  classical
  rw [mem_strictSignPatterns]
  simp only [cells605, Finset.mem_filter, Finset.mem_univ, true_and]
  have h (x : E605 d) (i : Fin n) :
      (if s i then a i x < b i else b i < a i x) ↔
        inwardOffset b s i < inwardForm a s i x := by
    cases hs : s i <;> simp [inwardForm, inwardOffset, hs]
  simp_rw [h]

/-- The realizable affine sign vectors consist of the bounded cells and
the sign vectors realized by strict directions. -/
theorem card_cells_add_card_directions {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (hd : d ≤ n) (hn : 0 < n) :
    (cells605 a b).card + (strictSignPatterns Set.univ a 0).card =
      (strictSignPatterns Set.univ a b).card := by
  classical
  have hDirection (s : Fin n → Bool) :
      s ∈ strictSignPatterns Set.univ a (0 : Fin n → ℝ) ↔
        ∃ v : E605 d, ∀ i, 0 < inwardForm a s i v := by
    rw [mem_strictSignPatterns]
    have hZero (i : Fin n) : inwardOffset 0 s i = 0 := by
      cases hs : s i <;> simp [inwardOffset, hs]
    simp only [hZero]
  have hBound (s : Fin n → Bool) (hs : s ∈ strictSignPatterns Set.univ a b) :
      ¬ bounded605 (region605 a b s) ↔ s ∈ strictSignPatterns Set.univ a (0 : Fin n → ℝ) := by
    obtain ⟨x, hx⟩ := (mem_strictSignPatterns a b s).mp hs
    have hX : x ∈ region605 a b s := (mem_region_iff_inward a b s x).mpr
      (fun i => (hx i).le)
    rw [hDirection]
    exact unbounded_iff_exists_strict_recession hSimple hd hn ⟨x, hX⟩
  have hUnion : cells605 a b ∪ strictSignPatterns Set.univ a 0 =
      strictSignPatterns Set.univ a b := by
    ext s
    rw [Finset.mem_union, mem_cells_iff_strict_and_bounded]
    constructor
    · rintro (⟨hs, _⟩ | hs)
      · exact hs
      · obtain ⟨v, hv⟩ := (hDirection s).mp hs
        exact exists_affine_sign_point_of_direction a b s hv
    · intro hs
      by_cases h : bounded605 (region605 a b s)
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ((hBound s hs).mp h)
  have hDisj : Disjoint (cells605 a b) (strictSignPatterns Set.univ a 0) := by
    refine Finset.disjoint_left.mpr (fun s hC hD => ?_)
    obtain ⟨hs, hB⟩ := (mem_cells_iff_strict_and_bounded a b s).mp hC
    exact (hBound s hs).mpr hD hB
  rw [← Finset.card_union_of_disjoint hDisj, hUnion]

/-- The number of bounded cells of a simple arrangement is the binomial
coefficient obtained by subtracting its unbounded chambers. -/
theorem card_cells_affine {d n : ℕ} {a : Forms605 (d + 1) (n + 1)}
    {b : Fin (n + 1) → ℝ} (hSimple : simple605 a b) (hd : d + 1 ≤ n + 1) :
    (cells605 a b).card = n.choose (d + 1) := by
  have h := card_cells_add_card_directions hSimple hd (by omega)
  rw [card_strictSignPatterns_directions hSimple hd,
    card_strictSignPatterns_affine (affineGeneralPosition_of_simple hSimple hd),
    Finset.sum_range_succ' (fun k => (n + 1).choose k)] at h
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ', Finset.sum_add_distrib] at h
  have hTail := Finset.sum_range_succ' (fun k => n.choose k) (d + 1)
  simp only [Nat.choose_zero_right] at hTail
  have hHead := Finset.sum_range_succ (fun k => n.choose k) (d + 1)
  omega

/-- This is the bounded-cell count in the scaling used by the frozen
three-dimensional average-diameter inequality. -/
theorem six_card_cells_three {n : ℕ} {a : Forms605 3 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (hn : 3 ≤ n) :
    6 * ((cells605 a b).card : ℝ) = ((n : ℝ) - 1) * (n - 2) * (n - 3) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [card_cells_affine (d := 2) hSimple hn]
    have hNat : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
      calc
        6 * n.choose 3 = n.descFactorial 3 := by
          simpa only [show Nat.factorial 3 = 6 by decide] using
            (Nat.descFactorial_eq_factorial_mul_choose n 3).symm
        _ = _ := by
          change n.descFactorial (2+1) = _
          rw [Nat.descFactorial_succ]
          change (n-2)*n.descFactorial (1+1) = _
          rw [Nat.descFactorial_succ]
          simp
          ring
    have he := congrArg (fun k : ℕ => (k : ℝ)) hNat
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega)] at he
    push_cast
    linear_combination he

end ArrangementIncidence
