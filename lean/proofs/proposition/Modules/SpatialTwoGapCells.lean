import SpatialTwoGaps

namespace SpatialMomentNormals

private theorem abs_triplePoint_le_of_abs {R A B C : ℝ} (hR : 0 ≤ R)
    (hA : |A| ≤ R) (hB : |B| ≤ R) (hC : |C| ≤ R) (j : Fin 3) :
    |triplePoint A B C j| ≤ R^3+3*R^2+3*R := by
  have hAB := mul_le_mul hA hB (abs_nonneg B) hR
  have hAC := mul_le_mul hA hC (abs_nonneg C) hR
  have hBC := mul_le_mul hB hC (abs_nonneg C) hR
  have hABC := mul_le_mul hAB hC (abs_nonneg C) (mul_nonneg hR hR)
  have hR3 : 0 ≤ R^3 := by positivity
  fin_cases j
  · change |-(A*B*C)| ≤ _
    rw [abs_neg,abs_mul,abs_mul]
    nlinarith [sq_nonneg R]
  · change |A*B+A*C+B*C| ≤ _
    have h : |A*B+A*C+B*C| ≤ |A*B|+|A*C|+|B*C| := by
      linarith [abs_add_le (A*B+A*C) (B*C),abs_add_le (A*B) (A*C)]
    simp only [abs_mul] at h
    nlinarith [sq_nonneg R]
  · change |-(A+B+C)| ≤ _
    rw [abs_neg]
    have h : |A+B+C| ≤ |A|+|B|+|C| := by
      linarith [abs_add_le (A+B) C,abs_add_le A B]
    nlinarith [sq_nonneg R]

private theorem lt_nat_midpoint_iff (k l : ℕ) : (k : ℝ) < (l : ℝ)+1/2 ↔ k ≤ l := by
  constructor
  · intro h
    by_contra! hNe
    have he : ((l : ℝ)+1) ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
    linarith
  · intro h
    have he : (k : ℝ) ≤ l := by exact_mod_cast h
    linarith

private theorem nat_midpoint_lt_iff (k l : ℕ) : (l : ℝ)+1/2 < (k : ℝ) ↔ l < k := by
  constructor
  · intro h
    by_contra! hNe
    have he : (k : ℝ) ≤ l := by exact_mod_cast hNe
    linarith
  · intro h
    have he : ((l : ℝ)+1) ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
    linarith

def twoGapSigns (m a b : ℕ) : Fin (m+1) → Bool :=
  Fin.lastCases true (fun i => decide (a < sampleIndex i ∧ sampleIndex i ≤ b))

@[simp] theorem twoGapSigns_sample {m a b : ℕ} (i : Fin m) :
    twoGapSigns m a b i.castSucc = decide (a < sampleIndex i ∧ sampleIndex i ≤ b) := by
  simp [twoGapSigns]

@[simp] theorem twoGapSigns_cut (m a b : ℕ) : twoGapSigns m a b (Fin.last m) = true := by
  simp [twoGapSigns]

private theorem two_gap_witness {m a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b < m) :
    ∃ x : Coefficients, ∀ i, if twoGapSigns m a b i then
      arrangementForms m i x < arrangementOffsets m i
      else arrangementOffsets m i < arrangementForms m i x := by
  let A : ℝ := (a : ℝ)+1/2
  let B : ℝ := (b : ℝ)+1/2
  let d := cutValue m (pairDirection A B)
  let e : ℝ := 1/(1+|d|)
  let x := triplePoint A B (1-e)
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (b : ℝ)+1 ≤ m := by exact_mod_cast hb
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hAR : 1 ≤ A ∧ A ≤ (m : ℝ) := by dsimp [A]; constructor <;> linarith
  have hBR : 1 ≤ B ∧ B ≤ (m : ℝ) := by dsimp [B]; constructor <;> linarith
  have hmR : (1 : ℝ) ≤ m := hAR.1.trans hAR.2
  have he : 0 < e := by dsimp [e]; positivity
  have hED : e*d < 1 := by
    have hDen : 0 < 1+|d| := by positivity
    dsimp [e]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    apply (div_lt_one hDen).mpr
    linarith [le_abs_self d]
  refine ⟨x,fun i => ?_⟩
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
  · simp only [twoGapSigns_sample,arrangementForms_old,arrangementOffsets_old]
    let k := sampleIndex j
    have hK : (1 : ℝ) ≤ k := by exact_mod_cast (sampleIndex_bounds j).1
    have hKC : 0 < (k : ℝ)-(1-e) := by linarith
    have hf := eval_triplePoint A B (1-e) k
    by_cases hk : a < k ∧ k ≤ b
    · have hKa : A < k := (nat_midpoint_lt_iff k a).mpr hk.1
      have hKb : (k : ℝ) < B := (lt_nat_midpoint_iff k b).mpr hk.2
      have hProd := mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (sub_pos.mpr hKa) (sub_neg.mpr hKb)) hKC
      change if decide (a < k ∧ k ≤ b) then eval k x < -(k : ℝ)^3 else -(k : ℝ)^3 < eval k x
      rw [ite_eq_left (decide_eq_true hk)]
      change (k : ℝ)^3+eval k x = _ at hf
      linarith
    · have hProd : 0 < ((k : ℝ)-A)*((k : ℝ)-B)*((k : ℝ)-(1-e)) := by
        by_cases h : k ≤ a
        · have hKa : (k : ℝ) < A := (lt_nat_midpoint_iff k a).mpr h
          have hKb : (k : ℝ) < B := (lt_nat_midpoint_iff k b).mpr (by omega)
          exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hKa) (sub_neg.mpr hKb)) hKC
        · have hKa : A < (k : ℝ) := (nat_midpoint_lt_iff k a).mpr (by omega)
          have hKb : B < (k : ℝ) := (nat_midpoint_lt_iff k b).mpr (by omega)
          exact mul_pos (mul_pos (sub_pos.mpr hKa) (sub_pos.mpr hKb)) hKC
      change if decide (a < k ∧ k ≤ b) then eval k x < -(k : ℝ)^3 else -(k : ℝ)^3 < eval k x
      simp only [hk,decide_false,Bool.false_eq_true,ite_false]
      change (k : ℝ)^3+eval k x = _ at hf
      linarith
  · simp only [twoGapSigns_cut,arrangementForms_cut,arrangementOffsets_cut,ite_true]
    have hBase := cutValue_triplePoint_lt_zero hAR hBR ⟨le_rfl,hmR⟩
    have hMove := congrArg (cutForm m) (triplePoint_shift_last A B 1 (1-e))
    simp only [cutForm_apply,map_add,map_smul,smul_eq_mul] at hMove
    change cutValue m x = cutValue m (triplePoint A B 1)+(1-(1-e))*d at hMove
    linarith

/-- Except for the pair of outermost gaps, the cut bounds the chamber
which is above the old planes outside the two gaps. -/
theorem two_gap_cell {m a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b < m)
    (hSafe : a ≠ 1 ∨ b+1 ≠ m) :
    twoGapSigns m a b ∈ cells605 (arrangementForms m) (arrangementOffsets m) := by
  classical
  let s := twoGapSigns m a b
  let R : ℝ := 4+2*(m : ℝ)^3+m
  let L := R^3+3*R^2+3*R
  obtain ⟨p,hp⟩ := two_gap_witness ha hab hb
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have direct (x : Coefficients) (hx : ∀ i, if s i then
      arrangementForms m i x < arrangementOffsets m i
      else arrangementOffsets m i < arrangementForms m i x) (j : Fin 3) : |x j| ≤ L := by
    have sample (k : ℕ) (hk : 1 ≤ k ∧ k ≤ m) :
        if decide (a < k ∧ k ≤ b) then (k : ℝ)^3+eval k x < 0
        else 0 < (k : ℝ)^3+eval k x := by
      let idx : Fin m := ⟨k-1,by omega⟩
      have hK : sampleIndex idx = k := by change k-1+1=k; omega
      have h := hx idx.castSucc
      simp only [s,twoGapSigns_sample,arrangementForms_old,arrangementOffsets_old,hK] at h
      by_cases hK : a < k ∧ k ≤ b <;> simp [hK] at h ⊢ <;> linarith
    have hA0 : 0 < (a : ℝ)^3+eval a x := by
      simpa using sample a ⟨ha,by omega⟩
    have hA1 : ((a : ℝ)+1)^3+eval ((a : ℝ)+1) x < 0 := by
      have h := sample (a+1) (by omega)
      simp [show a+1 ≤ b by omega] at h
      exact h
    have hB0 : (b : ℝ)^3+eval b x < 0 := by simpa [hab] using sample b (by omega)
    have hB1 : 0 < ((b : ℝ)+1)^3+eval ((b : ℝ)+1) x := by
      simpa using sample (b+1) (by omega)
    have habR : (a : ℝ)+1 ≤ b := by exact_mod_cast hab
    obtain ⟨A,B,C,hAL,hAR,hBL,hBR,he⟩ := eq_triplePoint_of_two_gaps x
      (by linarith) (by linarith) habR hA0 hA1 hB0 hB1
    have hOne : 0 < (1 : ℝ)^3+eval 1 x := by
      have hn : ¬ a < 1 := by omega
      simpa [hn] using sample 1 (by omega)
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hbR : (b : ℝ)+1 ≤ m := by exact_mod_cast hb
    have hC₁ : C < 1 := by
      rw [he,eval_triplePoint] at hOne
      have ht : 0 < (1-A)*(1-B) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      rcases mul_pos_iff.mp hOne with ⟨_,h⟩ | ⟨h,_⟩
      · linarith
      · linarith
    have hCut : cutValue m (triplePoint A B C) ≤ 1 := by
      have h := hx (Fin.last m)
      simp only [s,twoGapSigns_cut,arrangementForms_cut,arrangementOffsets_cut,ite_true,he] at h
      exact h.le
    have hAr : 1 ≤ A ∧ A ≤ (m : ℝ) := by constructor <;> linarith
    have hBr : 1 ≤ B ∧ B ≤ (m : ℝ) := by constructor <;> linarith
    have hSafeR : (2 : ℝ) ≤ A ∨ B ≤ (m : ℝ)-1 := by
      rcases hSafe with hA | hB
      · have h : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
        exact Or.inl (by linarith)
      · have h : (b : ℝ)+2 ≤ m := by exact_mod_cast (show b+2 ≤ m by omega)
        exact Or.inr (by linarith)
    have hC₀ := lower_bound_exterior_root hAr hBr (by linarith) hSafeR hC₁.le hCut
    have hm3 : 0 ≤ (m : ℝ)^3 := by positivity
    rw [he]
    exact abs_triplePoint_le_of_abs hR
      (by rw [abs_le]; dsimp [R]; constructor <;> linarith [hAr.1,hAr.2])
      (by rw [abs_le]; dsimp [R]; constructor <;> linarith [hBr.1,hBr.2])
      (by rw [abs_le]; dsimp [R]; constructor <;> linarith) j
  have hBounded : bounded605 (region605 (arrangementForms m) (arrangementOffsets m) s) := by
    refine ⟨3*L,fun x hx j => ?_⟩
    let y : Coefficients := (1/2 : ℝ) • (x+p)
    have hy : ∀ i, if s i then arrangementForms m i y < arrangementOffsets m i
        else arrangementOffsets m i < arrangementForms m i y := by
      intro i
      have hX := show if s i then arrangementForms m i x ≤ arrangementOffsets m i
        else arrangementOffsets m i ≤ arrangementForms m i x from hx i
      have hP := hp i
      change (if s i then _ else _) at hP
      have hMid : arrangementForms m i y = (arrangementForms m i x+arrangementForms m i p)/2 := by
        simp [y,map_add,smul_eq_mul]
        ring
      rw [hMid]
      cases h : s i <;> simp [h] at hX hP ⊢ <;> linarith
    have hxj : y j = (x j+p j)/2 := by change (1/2 : ℝ)*(x j+p j) = _; ring
    have hP := abs_le.mp (direct p hp j)
    have hY := abs_le.mp (direct y hy j)
    rw [abs_le]
    constructor <;> linarith
  change s ∈ cells605 (arrangementForms m) (arrangementOffsets m)
  simp only [cells605,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨⟨p,hp⟩,hBounded⟩

end SpatialMomentNormals
