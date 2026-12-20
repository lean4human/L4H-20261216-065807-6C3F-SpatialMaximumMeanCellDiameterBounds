import ArrangementTupleOutsideSigns
import ArrangementFacetCounting

namespace ArrangementIncidence

/-- An edge-clear tuple of d+1 planes defines a bounded cell with exactly
those planes as facets. -/
theorem exists_cell_with_facets_of_clear {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    {hSimple : simple605 a b} (hd : 0 < d) {T : ConcurrenceTuple d n}
    (hClear : tupleEdgesClear hSimple T) :
    ∃ s ∈ cells605 a b, cellFacetIndices a b s = T.1 := by
  classical
  have hPos : 0 < T.1.card := by rw [T.2]; omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hPos
  let j₀ : T.1 := ⟨j, hj⟩
  let v := tupleVertex hSimple T
  let s (k : Fin n) := if hk : k ∈ T.1 then decide (a k (v ⟨k, hk⟩) < b k)
    else decide (a k (v j₀) < b k)
  let gap (k : Fin n) (x : E605 d) := inwardForm a s k x - inwardOffset b s k
  have hGap (k : Fin n) (x : E605 d) :
      gap k x = if s k then -(a k x - b k) else a k x - b k := by
    cases hk : s k
    · simp [gap, inwardForm, inwardOffset, hk]
    · simp [gap, inwardForm, inwardOffset, hk, sub_eq_add_neg, add_comm]
  have hOpposite (i : T.1) : 0 < gap i (v i) := by
    have hNe := tupleVertex_off_opposite_plane hSimple T i
    by_cases hlt : a i (v i) < b i
    · have hS : s i = true := by simp [s, i.property, hlt]
      rw [hGap, hS]
      simpa using (sub_pos.mpr hlt)
    · have hS : s i = false := by simp [s, i.property, hlt]
      rw [hGap, hS]
      simpa using (sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt hlt) hNe.symm))
  have hOutside (k : Fin n) (hk : k ∉ T.1) (i : T.1) : 0 < gap k (v i) := by
    have hNe := tupleVertex_off_outside_plane hSimple T i hk
    have hIff := outside_plane_sign_constant hClear hk i j₀
    by_cases hlt : a k (v j₀) < b k
    · have hS : s k = true := by simp [s, hk, hlt]
      rw [hGap, hS]
      simpa using (sub_pos.mpr (hIff.mpr hlt))
    · have hS : s k = false := by simp [s, hk, hlt]
      rw [hGap, hS]
      exact sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt (fun he => hlt (hIff.mp he))) hNe.symm)
  have hCorner (k : Fin n) (i : T.1) : 0 ≤ gap k (v i) := by
    by_cases hk : k ∈ T.1
    · let k' : T.1 := ⟨k, hk⟩
      by_cases hi : i = k'
      · subst i
        exact (hOpposite k').le
      · have he := tupleVertex_on_plane hSimple T hi
        change a k (v i) = b k at he
        rw [hGap, he, sub_self]
        split <;> simp
    · exact (hOutside k hk i).le
  have hMix (c : T.1 → ℝ) (hc : ∑ i, c i = 1) (k : Fin n) :
      gap k (∑ i, c i • v i) = ∑ i, c i * gap k (v i) := by
    simp only [gap, map_sum, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hc, one_mul]
  have hWeight {x : E605 d} (hx : x ∈ region605 a b s) (i : T.1) :
      0 ≤ tupleWeight hSimple T x i := by
    have hx' := (mem_region_iff_inward a b s x).mp hx i
    have hNon : 0 ≤ gap i x := sub_nonneg.mpr hx'
    have he : tupleWeight hSimple T x i * gap i (v i) = gap i x := by
      rw [hGap, hGap]
      dsimp only [v]
      cases s i <;> simp only [Bool.false_eq_true, ite_false, ite_true,
        mul_neg, tupleVertex_weight_gap]
    exact nonneg_of_mul_nonneg_left (he ▸ hNon) (hOpposite i)
  have hOutsideStrict {x : E605 d} (hx : x ∈ region605 a b s) (k : Fin n) (hk : k ∉ T.1) :
      0 < gap k x := by
    obtain ⟨hSum, hX⟩ := tuple_barycentric hSimple T x
    let c := tupleWeight hSimple T x
    have hC : ∃ i, 0 < c i := by
      by_contra! h
      have hBound : (∑ i, c i) ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
      change (∑ i, c i) = 1 at hSum
      linarith
    obtain ⟨i, hi⟩ := hC
    rw [← hX, hMix _ hSum]
    have hMono : c i * gap k (v i) ≤ ∑ j, c j * gap k (v j) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hWeight hx j) (hCorner k j)) (Finset.mem_univ i)
    exact (mul_pos hi (hOutside k hk i)).trans_le hMono
  have hBound : bounded605 (region605 a b s) := by
    refine ⟨∑ i, ‖v i‖, fun x hx k => ?_⟩
    obtain ⟨hSum, hX⟩ := tuple_barycentric hSimple T x
    let c := tupleWeight hSimple T x
    have hC (i : T.1) : c i ≤ 1 := by
      have hLe : c i ≤ ∑ j, c j :=
        Finset.single_le_sum (fun j _ => hWeight hx j) (Finset.mem_univ i)
      exact hLe.trans_eq hSum
    have hNorm : ‖x‖ ≤ ∑ i, ‖v i‖ := by
      rw [← hX]
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hWeight hx i)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hC i)
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x k).trans hNorm
  let c₀ : T.1 → ℝ := fun _ => ((T.1.card : ℕ) : ℝ)⁻¹
  have hC₀ (i : T.1) : 0 < c₀ i := by dsimp [c₀]; exact inv_pos.mpr (by exact_mod_cast hPos)
  have hCsum : ∑ i, c₀ i = 1 := by
    simp only [c₀, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hPos.ne')
  let center : E605 d := ∑ i, c₀ i • v i
  have hCenter (k : Fin n) : 0 < gap k center := by
    rw [hMix c₀ hCsum]
    have hAt : ∃ i, 0 < gap k (v i) := by
      by_cases hk : k ∈ T.1
      · exact ⟨⟨k, hk⟩, hOpposite ⟨k, hk⟩⟩
      · exact ⟨j₀, hOutside k hk j₀⟩
    obtain ⟨i, hi⟩ := hAt
    have hLe : c₀ i * gap k (v i) ≤ ∑ j, c₀ j * gap k (v j) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hC₀ j).le (hCorner k j)) (Finset.mem_univ i)
    exact (mul_pos (hC₀ i) hi).trans_le hLe
  have hs : s ∈ cells605 a b := by
    simp only [cells605, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨center, fun k => ?_⟩, hBound⟩
    have h := hCenter k
    rw [hGap] at h
    cases hk : s k <;> simpa [hk, sub_pos] using h
  refine ⟨s, hs, ?_⟩
  ext k
  simp only [cellFacetIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hk
    have he := (mem_activePlanes a b x.1 k).mp hx
    have hStrict := hOutsideStrict x.2.1 k hk
    rw [hGap, he, sub_self] at hStrict
    split at hStrict <;> simp at hStrict
  · intro hk
    let k' : T.1 := ⟨k, hk⟩
    have hCard : 0 < (T.1.erase k).card := by
      rw [Finset.card_erase_of_mem hk, T.2, Nat.add_sub_cancel]
      exact hd
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hCard
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
    let i' : T.1 := ⟨i, hm⟩
    have hv : v i' ∈ region605 a b s :=
      (mem_region_iff_inward a b s _).mpr (fun r => sub_nonneg.mp (hCorner r i'))
    have hSub : T.1.erase i ⊆ activePlanes a b (v i') := by
      intro r hr
      obtain ⟨hne', hr'⟩ := Finset.mem_erase.mp hr
      exact (mem_activePlanes a b _ r).mpr (tupleVertex_on_plane hSimple T
        (j := ⟨r, hr'⟩) (fun he => hne' (congrArg Subtype.val he).symm))
    have hFull := Finset.card_le_card hSub
    rw [Finset.card_erase_of_mem hm, T.2, Nat.add_sub_cancel] at hFull
    have hEq := le_antisymm (card_activePlanes_le hSimple _) hFull
    have hV := (vertex_iff_card_activePlanes hSimple s _).mpr ⟨hv, hEq⟩
    refine ⟨⟨v i', hV⟩, ?_⟩
    exact (mem_activePlanes a b _ k).mpr
      (tupleVertex_on_plane hSimple T (j := k') (fun he => hne (congrArg Subtype.val he)))

/-- Distinct clear tuples give distinct cells, since the facet
indices recover the tuple. -/
theorem card_cells_with_d_add_one_facets_ge {d n : ℕ}
    {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    (hd : 0 < d) (hdn : d ≤ n) :
    n - d ≤ ((cells605 a b).filter fun s => (cellFacetIndices a b s).card = d + 1).card := by
  classical
  let clear := {T : ConcurrenceTuple d n | tupleEdgesClear hSimple T}
  let proper := (cells605 a b).filter fun s => (cellFacetIndices a b s).card = d + 1
  let _ : Fintype clear := Fintype.ofFinite _
  have hs (T : clear) := exists_cell_with_facets_of_clear hd T.property
  let pick (T : clear) := Classical.choose (hs T)
  have hMem (T : clear) : pick T ∈ cells605 a b ∧ cellFacetIndices a b (pick T) = T.1 :=
    Classical.choose_spec (hs T)
  let f (T : clear) : proper :=
    ⟨pick T, Finset.mem_filter.mpr ⟨(hMem T).1, by rw [(hMem T).2, T.1.property]⟩⟩
  have hInj : Function.Injective f := by
    intro S T he
    have hId : pick S = pick T := congrArg Subtype.val he
    apply Subtype.ext
    apply Subtype.ext
    rw [← (hMem S).2, ← (hMem T).2, hId]
  have hUpper := Fintype.card_le_of_injective f hInj
  have hLower := card_tupleEdgesClear_ge hSimple hdn
  change n - d ≤ clear.ncard at hLower
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hLower
  exact hLower.trans (by simpa only [Fintype.card_coe] using hUpper)

end ArrangementIncidence
