import ArrangementOffsetForms
import Mathlib.Analysis.Convex.Basic

namespace ArrangementIncidence

private theorem card_erase_concurrenceTuple {d n : ℕ} (T : ConcurrenceTuple d n)
    (i : T.1) : (T.1.erase i).card = d := by
  rw [Finset.card_erase_of_mem i.property, T.2, Nat.add_sub_cancel]

/-- The vertex opposite one of the planes of a full tuple. -/
noncomputable def tupleVertex {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : ConcurrenceTuple d n) (i : T.1) : E605 d :=
  intersectionOfOffsets hSimple (card_erase_concurrenceTuple T i) b

theorem tupleVertex_on_plane {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : ConcurrenceTuple d n) {i j : T.1}
    (hne : i ≠ j) : a j (tupleVertex hSimple T i) = b j :=
  intersectionOfOffsets_apply hSimple (card_erase_concurrenceTuple T i) b
    (Finset.mem_erase.mpr ⟨fun he => hne (Subtype.ext he.symm), j.property⟩)

theorem tupleVertex_off_opposite_plane {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    (T : ConcurrenceTuple d n) (i : T.1) : a i (tupleVertex hSimple T i) ≠ b i := by
  classical
  intro h
  apply hSimple.2.2 T.1 T.2
  refine ⟨tupleVertex hSimple T i, fun j hj => ?_⟩
  by_cases he : j = i.1
  · rwa [he]
  · exact tupleVertex_on_plane hSimple T (j := ⟨j, hj⟩) (fun he' => he (congrArg Subtype.val he').symm)

noncomputable def tupleWeight {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : ConcurrenceTuple d n) (x : E605 d) (i : T.1) : ℝ :=
  (a i x - b i) / (a i (tupleVertex hSimple T i) - b i)

theorem tupleVertex_weight_gap {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : ConcurrenceTuple d n) (x : E605 d) (i : T.1) :
    tupleWeight hSimple T x i * (a i (tupleVertex hSimple T i) - b i) = a i x - b i :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr (tupleVertex_off_opposite_plane hSimple T i))

private theorem eval_weighted_tuple {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : ConcurrenceTuple d n)
    (c : T.1 → ℝ) (hc : ∑ i, c i = 1) (j : T.1) :
    a j (∑ i, c i • tupleVertex hSimple T i) =
      b j + c j * (a j (tupleVertex hSimple T j) - b j) := by
  classical
  simp only [map_sum, map_smul, smul_eq_mul]
  have hSum :
      (∑ i, c i * (a j (tupleVertex hSimple T i) - b j)) =
        c j * (a j (tupleVertex hSimple T j) - b j) := by
    rw [Finset.sum_eq_single j]
    · intro i _ hi
      rw [tupleVertex_on_plane hSimple T hi, sub_self, mul_zero]
    · simp
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hc, one_mul] at hSum
  linarith

/-- The signed evaluations at the tuple planes are barycentric
coordinates for the opposite vertices. -/
theorem tuple_barycentric {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : ConcurrenceTuple d n) (x : E605 d) :
    (∑ i, tupleWeight hSimple T x i) = 1 ∧
      (∑ i, tupleWeight hSimple T x i • tupleVertex hSimple T i) = x := by
  classical
  have hPos : 0 < T.1.card := by rw [T.2]; omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hPos
  let j' : T.1 := ⟨j, hj⟩
  let w := tupleWeight hSimple T x
  let c (i : T.1) :=
    if i = j' then 1 - ∑ k ∈ (Finset.univ : Finset T.1).erase j', w k else w i
  have hSame (i : T.1) (hi : i ≠ j') : c i = w i := by simp [c, hi]
  have hSum : (∑ i, c i) = 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j')]
    have hOff : (∑ i ∈ (Finset.univ : Finset T.1).erase j', c i) =
        ∑ i ∈ (Finset.univ : Finset T.1).erase j', w i :=
      Finset.sum_congr rfl (fun i hi => hSame i (Finset.mem_erase.mp hi).1)
    rw [hOff]
    simp [c]
  let y := ∑ i, c i • tupleVertex hSimple T i
  have hY : y = x := by
    have hZero : y - x = 0 := by
      apply eq_zero_of_zero_full_tuple hSimple (card_erase_concurrenceTuple T j')
      intro i hi
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
      let i' : T.1 := ⟨i, hm⟩
      have hne' : i' ≠ j' := fun he => hne (congrArg Subtype.val he)
      have hEval := eval_weighted_tuple hSimple T c hSum i'
      change a i y = b i + c i' * (a i (tupleVertex hSimple T i') - b i) at hEval
      rw [hSame i' hne', tupleVertex_weight_gap hSimple T x i'] at hEval
      rw [map_sub]
      linarith
    exact sub_eq_zero.mp hZero
  have hEq : c = w := by
    funext i
    by_cases hi : i = j'
    · subst i
      have hEval := eval_weighted_tuple hSimple T c hSum j'
      change a j y = b j + c j' * (a j (tupleVertex hSimple T j') - b j) at hEval
      rw [hY] at hEval
      have hGap := tupleVertex_weight_gap hSimple T x j'
      change w j' * (a j (tupleVertex hSimple T j') - b j) = a j x - b j at hGap
      apply mul_right_cancel₀ (sub_ne_zero.mpr (tupleVertex_off_opposite_plane hSimple T j'))
      linarith
    · exact hSame i hi
  rw [hEq] at hSum
  change (∑ i, w i) = 1 ∧ (∑ i, w i • tupleVertex hSimple T i) = x
  exact ⟨hSum, hEq ▸ hY⟩

end ArrangementIncidence
