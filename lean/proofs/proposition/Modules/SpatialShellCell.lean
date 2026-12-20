import SpatialTwoGaps

namespace SpatialMomentNormals

/-- The added plane bounds the chamber above every sample plane.
The endpoint inequalities and one interior sample bound the quadratic
coefficient in both directions. -/
theorem all_positive_cut_cell {m : ℕ} (hm : 3 ≤ m) :
    ∃ s ∈ cells605 (arrangementForms m) (arrangementOffsets m),
      s (Fin.last m) = true ∧ ∀ i : Fin m, s i.castSucc = false := by
  classical
  let s : Fin (m+1) → Bool := Fin.lastCases true (fun _ => false)
  have hS (i : Fin m) : s i.castSucc = false := by simp [s]
  have hLast : s (Fin.last m) = true := by simp [s]
  have hStrict : ∀ i, if s i then
      arrangementForms m i (0 : Coefficients) < arrangementOffsets m i
      else arrangementOffsets m i < arrangementForms m i (0 : Coefficients) := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · have hJ : (0 : ℝ) < sampleIndex j := by exact_mod_cast (sampleIndex_bounds j).1
      simp only [hS,arrangementForms_old,arrangementOffsets_old,Bool.false_eq_true,ite_false]
      simp [eval]
      positivity
    · simp [hLast,cutValue,eval]
  let M : ℝ := m
  have hmR : (3 : ℝ) ≤ M := by
    change (3 : ℝ) ≤ (m : ℝ)
    exact_mod_cast hm
  let R : ℝ := 100*(M+1)^4
  have hBounded : bounded605 (region605 (arrangementForms m) (arrangementOffsets m) s) := by
    refine ⟨R,fun p hp j => ?_⟩
    have old (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ m) : -(k : ℝ)^3 ≤ eval k p := by
      let i : Fin m := ⟨k-1,by omega⟩
      have hI : sampleIndex i = k := by change k-1+1=k; omega
      have hpI := show if s i.castSucc then
          arrangementForms m i.castSucc p ≤ arrangementOffsets m i.castSucc
        else arrangementOffsets m i.castSucc ≤ arrangementForms m i.castSucc p from hp _
      simpa [hS,hI] using hpI
    have hOne : -(1 : ℝ) ≤ eval 1 p := by simpa using old 1 (by omega) (by omega)
    have hTwo : -(8 : ℝ) ≤ eval 2 p := by
      norm_num at *
      have h := old 2 (by omega) (by omega)
      norm_num at h
      exact h
    have hEnd : -M^3 ≤ eval M p := old m (by omega) le_rfl
    have hCut : cutValue M p ≤ 1 := by
      have h := show if s (Fin.last m) then
          arrangementForms m (Fin.last m) p ≤ arrangementOffsets m (Fin.last m)
        else arrangementOffsets m (Fin.last m) ≤ arrangementForms m (Fin.last m) p from hp _
      simpa [hLast] using h
    have hSum : eval 1 p + eval M p ≤ 1 + p 2/2 := by
      change eval 1 p+eval M p-p 2/2 ≤ 1 at hCut
      linarith
    have hLower : -4-2*M^3 ≤ p 2 := by linarith
    have hInterp : (M-1)*eval 2 p =
        (M-2)*eval 1 p+eval M p-(M-1)*(M-2)*p 2 := by
      simp only [eval]
      ring
    have hUpper : p 2 ≤ 20+2*M^3 := by
      by_contra! hLarge
      have hE1 : eval 1 p ≤ 1+p 2/2+M^3 := by linarith
      have hWeighted :
          (M-2)*eval 1 p+eval M p ≤ (M-2)*(2+p 2/2+M^3)-M^3 := by
        have h := mul_le_mul_of_nonneg_left hE1 (show 0 ≤ M-3 by linarith)
        nlinarith [h]
      have hLow := mul_le_mul_of_nonneg_left hTwo (show 0 ≤ M-1 by linarith)
      have hE :
          (M-2)*((M-1)*p 2-p 2/2) ≤ (M-2)*(2+M^3)-M^3+8*(M-1) := by
        linarith [hInterp,hWeighted,hLow]
      have hCoef : M-2 ≤ (M-2)*(M-1-1/2) := by
        nlinarith [mul_nonneg (show 0 ≤ M-2 by linarith) (show 0 ≤ M-1-1/2-1 by linarith)]
      have hCoefMul := mul_le_mul_of_nonneg_right hCoef (show 0 ≤ p 2 by
        have hM3 : 0 ≤ M^3 := by positivity
        linarith)
      have hRhs :
          (M-2)*(2+M^3)-M^3+8*(M-1) ≤ (M-2)*(18+M^3) := by
        nlinarith [show 0 ≤ M^3 by positivity]
      have hLe : (M-2)*p 2 ≤ (M-2)*(18+M^3) := by
        linarith [hE,hCoefMul,hRhs]
      have hSmall := le_of_mul_le_mul_left hLe (show 0 < M-2 by linarith)
      have hM3 : 0 ≤ M^3 := by positivity
      linarith
    let B : ℝ := 22+3*M^3
    have hM3 : 0 ≤ M^3 := by positivity
    have hB : 0 ≤ B := by dsimp [B]; linarith
    have hP₂ : |p 2| ≤ B := by
      rw [abs_le]
      dsimp [B]
      constructor <;> linarith
    have hE₁ : |eval 1 p| ≤ B := by
      rw [abs_le]
      dsimp [B]
      constructor <;> linarith
    have hEM : |eval M p| ≤ B := by
      rw [abs_le]
      dsimp [B]
      constructor <;> linarith
    have hDiff : (M-1)*(p 1+(M+1)*p 2) = eval M p-eval 1 p := by
      simp only [eval]
      ring
    have hInner : |p 1+(M+1)*p 2| ≤ 2*B := by
      have h := calc
        (M-1)*|p 1+(M+1)*p 2| = |eval M p-eval 1 p| := by
          rw [← hDiff,abs_mul,abs_of_nonneg (show 0 ≤ M-1 by linarith)]
        _ ≤ |eval M p| + |eval 1 p| := abs_sub _ _
        _ ≤ 2*B := by linarith
      exact le_of_mul_le_mul_left (show (M-1)*|p 1+(M+1)*p 2| ≤ (M-1)*(2*B) by
        nlinarith [mul_nonneg (show 0 ≤ M-2 by linarith) hB]) (by linarith)
    have hP₁ : |p 1| ≤ (M+3)*B := by
      calc
        |p 1| = |(p 1+(M+1)*p 2) - (M+1)*p 2| := by rw [add_sub_cancel_right]
        _ ≤ |p 1+(M+1)*p 2| + |(M+1)*p 2| := abs_sub _ _
        _ ≤ (M+3)*B := by
          rw [abs_mul,abs_of_nonneg (show 0 ≤ M+1 by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hP₂ (show 0 ≤ M+1 by linarith)]
    have hE0 : p 0 = eval 1 p-p 1-p 2 := by simp [eval]; ring
    have hP₀ : |p 0| ≤ (M+5)*B := by
      rw [hE0]
      calc
        _ ≤ |eval 1 p-p 1|+|p 2| := abs_sub _ _
        _ ≤ |eval 1 p|+|p 1|+|p 2| := by linarith [abs_sub (eval 1 p) (p 1)]
        _ ≤ (M+5)*B := by linarith
    have hCommon : (M+5)*B ≤ R := by
      dsimp [B,R]
      nlinarith [show 0 ≤ M by linarith, sq_nonneg M, hM3,
        show 0 ≤ M^4 by positivity]
    fin_cases j
    · exact hP₀.trans hCommon
    · exact hP₁.trans (by nlinarith)
    · exact hP₂.trans (by nlinarith)
  have hMem : s ∈ cells605 (arrangementForms m) (arrangementOffsets m) := by
    simp only [cells605,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨⟨0,hStrict⟩,hBounded⟩
  exact ⟨s,hMem,hLast,hS⟩

end SpatialMomentNormals
