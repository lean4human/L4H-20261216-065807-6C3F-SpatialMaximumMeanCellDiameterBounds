import SpatialRealization

namespace SpatialMomentNormals

def sampleIndex {m : ℕ} (i : Fin m) : ℕ := i.val + 1

theorem sampleIndex_injective {m : ℕ} : Function.Injective (@sampleIndex m) := by
  intro i j h
  apply Fin.ext
  exact Nat.add_right_cancel h

theorem sampleIndex_bounds {m : ℕ} (i : Fin m) : 1 ≤ sampleIndex i ∧ sampleIndex i ≤ m :=
  ⟨Nat.succ_pos _, i.isLt⟩

noncomputable def arrangementForms (m : ℕ) : Forms605 3 (m+1) :=
  Fin.lastCases (cutForm m) (fun i => sampleForm (sampleIndex i))

def arrangementOffsets (m : ℕ) : Fin (m+1) → ℝ :=
  Fin.lastCases 1 (fun i => -(sampleIndex i : ℝ)^3)

@[simp] theorem arrangementForms_old {m : ℕ} (i : Fin m) (p : Coefficients) :
    arrangementForms m i.castSucc p = eval (sampleIndex i) p := by
  simp [arrangementForms]

@[simp] theorem arrangementForms_cut (m : ℕ) (p : Coefficients) :
    arrangementForms m (Fin.last m) p = cutValue m p := by
  simp [arrangementForms]

@[simp] theorem arrangementOffsets_old {m : ℕ} (i : Fin m) :
    arrangementOffsets m i.castSucc = -(sampleIndex i : ℝ)^3 := by
  simp [arrangementOffsets]

@[simp] theorem arrangementOffsets_cut (m : ℕ) : arrangementOffsets m (Fin.last m) = 1 := by
  simp [arrangementOffsets]

private theorem real_sample_ne {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    (sampleIndex i : ℝ) ≠ (sampleIndex j : ℝ) := by
  intro hEq
  exact h (sampleIndex_injective (by exact_mod_cast hEq))

private theorem cut_pair_ne_zero {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    cutValue m (pairDirection (sampleIndex i) (sampleIndex j)) ≠ 0 := by
  wlog hlt : sampleIndex i < sampleIndex j generalizing i j
  · have hSwap : pairDirection (sampleIndex i) (sampleIndex j) =
        pairDirection (sampleIndex j) (sampleIndex i) := by
      simp only [pairDirection, mul_comm (sampleIndex i : ℝ), add_comm (sampleIndex i : ℝ)]
    rw [hSwap]
    exact this h.symm (lt_of_le_of_ne (Nat.le_of_not_gt hlt) (ne_comm.mp (fun he => h (sampleIndex_injective he))))
  have hs := cutValue_pairDirection_sign (sampleIndex_bounds i).1 hlt (sampleIndex_bounds j).2
  split at hs
  · rw [hs]
    norm_num
  · exact ne_of_gt hs

private theorem sample_triangle_eq {m : ℕ} {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {p : Coefficients}
    (hp : eval (sampleIndex i) p = -(sampleIndex i : ℝ)^3 ∧
      eval (sampleIndex j) p = -(sampleIndex j : ℝ)^3 ∧
      eval (sampleIndex k) p = -(sampleIndex k : ℝ)^3) :
    p = triplePoint (sampleIndex i) (sampleIndex j) (sampleIndex k) := by
  obtain ⟨q, _, hu⟩ := find_old_triple_intersection (real_sample_ne hij)
    (real_sample_ne hik) (real_sample_ne hjk)
  rw [hu p hp]
  symm
  apply hu
  constructor
  · have h := eval_triplePoint (sampleIndex i) (sampleIndex j) (sampleIndex k) (sampleIndex i)
    simp only [sub_self, zero_mul] at h
    linarith
  constructor
  · have h := eval_triplePoint (sampleIndex i) (sampleIndex j) (sampleIndex k) (sampleIndex j)
    simp only [sub_self, mul_zero, zero_mul] at h
    linarith
  · have h := eval_triplePoint (sampleIndex i) (sampleIndex j) (sampleIndex k) (sampleIndex k)
    simp only [sub_self, mul_zero] at h
    linarith

private theorem real_sample_bounds {m : ℕ} (i : Fin m) :
    (1 : ℝ) ≤ sampleIndex i ∧ (sampleIndex i : ℝ) ≤ m := by
  exact ⟨by exact_mod_cast (sampleIndex_bounds i).1, by exact_mod_cast (sampleIndex_bounds i).2⟩

private theorem old_index {m : ℕ} {i : Fin (m+1)} (h : i ≠ Fin.last m) :
    ∃ j : Fin m, i = j.castSucc :=
  (Fin.eq_castSucc_or_eq_last i).resolve_right h

theorem three_old {m : ℕ} {T : Finset (Fin (m+1))} (hT : T.card = 3)
    (hc : Fin.last m ∉ T) :
    ∃ i j k : Fin m, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ T = {i.castSucc, j.castSucc, k.castSucc} := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hT
  obtain ⟨i,rfl⟩ := old_index (i := a) (fun h => hc (h ▸ by simp))
  obtain ⟨j,rfl⟩ := old_index (i := b) (fun h => hc (h ▸ by simp))
  obtain ⟨k,rfl⟩ := old_index (i := c) (fun h => hc (h ▸ by simp))
  exact ⟨i,j,k,fun h => hab (congrArg Fin.castSucc h),fun h => hac (congrArg Fin.castSucc h),
    fun h => hbc (congrArg Fin.castSucc h),rfl⟩

private theorem two_old_and_cut {m : ℕ} {T : Finset (Fin (m+1))} (hT : T.card = 3)
    (hc : Fin.last m ∈ T) :
    ∃ i j : Fin m, i ≠ j ∧ T = {i.castSucc, j.castSucc, Fin.last m} := by
  have hcard : (T.erase (Fin.last m)).card = 2 := by
    rw [Finset.card_erase_of_mem hc,hT]
  obtain ⟨a,b,hab,hset⟩ := Finset.card_eq_two.mp hcard
  have hma : a ∈ T.erase (Fin.last m) := by rw [hset]; simp
  have hmb : b ∈ T.erase (Fin.last m) := by rw [hset]; simp
  obtain ⟨i,rfl⟩ := old_index (Finset.mem_erase.mp hma).1
  obtain ⟨j,rfl⟩ := old_index (Finset.mem_erase.mp hmb).1
  refine ⟨i,j,fun h => hab (congrArg Fin.castSucc h),?_⟩
  rw [← Finset.insert_erase hc,hset]
  ext t
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

private theorem sample_no_four {m : ℕ} {T : Finset (Fin (m+1))} (hT : T.card = 4)
    (hp : ∀ i ∈ T, arrangementForms m i p = arrangementOffsets m i) : False := by
  by_cases hc : Fin.last m ∈ T
  · have hcard : (T.erase (Fin.last m)).card = 3 := by rw [Finset.card_erase_of_mem hc,hT]
    obtain ⟨i,j,k,hij,hik,hjk,hset⟩ :=
      three_old hcard (Finset.notMem_erase (Fin.last m) T)
    have old_mem (t : Fin (m+1)) (ht : t ∈ {i.castSucc,j.castSucc,k.castSucc}) : t ∈ T :=
      (Finset.mem_erase.mp (hset ▸ ht)).2
    have hEq := sample_triangle_eq hij hik hjk
      ⟨by simpa using hp _ (old_mem i.castSucc (by simp)),
        by simpa using hp _ (old_mem j.castSucc (by simp)),
        by simpa using hp _ (old_mem k.castSucc (by simp))⟩
    have hCut : cutValue m p = 1 := by simpa using hp _ hc
    rw [hEq] at hCut
    linarith [cutValue_triplePoint_lt_zero (real_sample_bounds i) (real_sample_bounds j)
      (real_sample_bounds k)]
  · obtain ⟨a,S,ha,hs,hcard⟩ := Finset.card_eq_succ.mp hT
    have hSub : S ⊆ T := hs ▸ Finset.subset_insert a S
    obtain ⟨i,j,k,hij,hik,hjk,hset⟩ := three_old hcard (fun h => hc (hSub h))
    have haT : a ∈ T := hs ▸ Finset.mem_insert_self a S
    obtain ⟨l,rfl⟩ := old_index (fun h => hc (h ▸ haT))
    have old_mem (t : Fin (m+1)) (ht : t ∈ {i.castSucc,j.castSucc,k.castSucc}) : t ∈ T :=
      hSub (hset ▸ ht)
    have hEq := sample_triangle_eq hij hik hjk
      ⟨by simpa using hp _ (old_mem i.castSucc (by simp)),
        by simpa using hp _ (old_mem j.castSucc (by simp)),
        by simpa using hp _ (old_mem k.castSucc (by simp))⟩
    have hL : eval (sampleIndex l) p = -(sampleIndex l : ℝ)^3 := by simpa using hp _ haT
    have hProd := eval_triplePoint (sampleIndex i) (sampleIndex j) (sampleIndex k) (sampleIndex l)
    rw [← hEq,hL,add_neg_cancel] at hProd
    have hNe (t : Fin m) (ht : t.castSucc ∈ S) : (sampleIndex l : ℝ) - sampleIndex t ≠ 0 :=
      sub_ne_zero.mpr (real_sample_ne (fun h => ha (h ▸ ht)))
    exact (mul_ne_zero (mul_ne_zero (hNe i (hset ▸ by simp)) (hNe j (hset ▸ by simp)))
      (hNe k (hset ▸ by simp))) hProd.symm

/-- The sample planes and cut form a simple arrangement in three dimensions. -/
theorem arrangement_simple (m : ℕ) : simple605 (arrangementForms m) (arrangementOffsets m) := by
  refine ⟨?_,?_,?_⟩
  · intro i h
    have hEval := congrArg (fun f : Coefficients →ₗ[ℝ] ℝ => f ![1,0,0]) h
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · simp [eval] at hEval
    · simp [cutValue,eval] at hEval
  · intro T hT
    by_cases hc : Fin.last m ∈ T
    · obtain ⟨i,j,hij,rfl⟩ := two_old_and_cut hT hc
      simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
        arrangementForms_old, arrangementForms_cut, arrangementOffsets_old, arrangementOffsets_cut]
        using find_cut_triple_intersection (real_sample_ne hij) (cut_pair_ne_zero hij)
    · obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := three_old hT hc
      simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
        arrangementForms_old, arrangementOffsets_old]
        using find_old_triple_intersection (real_sample_ne hij) (real_sample_ne hik) (real_sample_ne hjk)
  · rintro T hT ⟨p,hp⟩
    exact sample_no_four hT hp

end SpatialMomentNormals
