import SpatialMomentNormals

namespace SpatialMomentNormals

noncomputable def sampleForm (t : ℝ) : Coefficients →ₗ[ℝ] ℝ :=
  LinearMap.proj 0 + t • LinearMap.proj 1 + t^2 • LinearMap.proj 2

noncomputable def cutForm (m : ℝ) : Coefficients →ₗ[ℝ] ℝ :=
  sampleForm 1 + sampleForm m - (1/2 : ℝ) • LinearMap.proj 2

@[simp] theorem sampleForm_apply (t : ℝ) (p : Coefficients) : sampleForm t p = eval t p := by
  simp [sampleForm, eval, smul_eq_mul, mul_comm]

@[simp] theorem cutForm_apply (m : ℝ) (p : Coefficients) : cutForm m p = cutValue m p := by
  simp [cutForm,cutValue,smul_eq_mul,div_eq_mul_inv,mul_comm]

def triplePoint (a b c : ℝ) : Coefficients :=
  ![-(a*b*c),a*b+a*c+b*c,-(a+b+c)]

theorem eval_triplePoint (a b c t : ℝ) :
    t^3 + eval t (triplePoint a b c) = (t-a)*(t-b)*(t-c) := by
  simp [eval,triplePoint]
  ring

/-- The cut is strictly beyond every vertex of the old arrangement. -/
theorem cutValue_triplePoint_lt_zero {m a b c : ℝ}
    (ha : 1 ≤ a ∧ a ≤ m) (hb : 1 ≤ b ∧ b ≤ m) (hc : 1 ≤ c ∧ c ≤ m) :
    cutValue m (triplePoint a b c) < 0 := by
  have hM : 1 ≤ m := ha.1.trans ha.2
  have hOne : (1-a)*(1-b)*(1-c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg_of_nonpos_of_nonpos (by linarith [ha.1]) (by linarith [hb.1])) (by linarith [hc.1])
  have hProd : (m-a)*(m-b) ≤ (m-1)*(m-1) := mul_le_mul
    (by linarith [ha.1]) (by linarith [hb.1]) (by linarith [hb.2]) (by linarith)
  have hEnd : (m-a)*(m-b)*(m-c) ≤ (m-1)^3 := by
    have h := mul_le_mul hProd (show m-c ≤ m-1 by linarith [hc.1])
      (show 0 ≤ m-c by linarith [hc.2]) (mul_nonneg (by linarith) (by linarith))
    simpa only [pow_succ,pow_zero,one_mul] using h
  have hA := eval_triplePoint a b c 1
  have hZ := eval_triplePoint a b c m
  change eval 1 (triplePoint a b c) + eval m (triplePoint a b c) - (-(a+b+c))/2 < 0
  nlinarith [ha.2,hb.2,hc.2,sq_nonneg (m-1)]

theorem find_old_triple_intersection {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃! q : Coefficients,
      eval a q = -a^3 ∧ eval b q = -b^3 ∧ eval c q = -c^3 := by
  let r := triplePoint a b c
  have hA : eval a r = -a^3 := by
    have h := eval_triplePoint a b c a
    simp only [sub_self,zero_mul] at h
    linarith
  have hB : eval b r = -b^3 := by
    have h := eval_triplePoint a b c b
    simp only [sub_self,mul_zero,zero_mul] at h
    linarith
  have hC : eval c r = -c^3 := by
    have h := eval_triplePoint a b c c
    simp only [sub_self,mul_zero] at h
    linarith
  refine ⟨r,⟨hA,hB,hC⟩,fun p hp => ?_⟩
  apply sub_eq_zero.mp
  apply eq_zero_of_three_zeros hab hac hbc
  · rw [← sampleForm_apply,map_sub,sampleForm_apply,sampleForm_apply,hp.1,hA,sub_self]
  · rw [← sampleForm_apply,map_sub,sampleForm_apply,sampleForm_apply,hp.2.1,hB,sub_self]
  · rw [← sampleForm_apply,map_sub,sampleForm_apply,sampleForm_apply,hp.2.2,hC,sub_self]

theorem find_cut_triple_intersection {m a b : ℝ} (hab : a ≠ b)
    (hCut : cutValue m (pairDirection a b) ≠ 0) :
    ∃! q : Coefficients, eval a q = -a^3 ∧ eval b q = -b^3 ∧ cutValue m q = 1 := by
  let r := triplePoint a b 0
  let d := pairDirection a b
  let z := (1-cutValue m r)/cutValue m d
  let q := r + z • d
  have hA : eval a r = -a^3 := by
    have h := eval_triplePoint a b 0 a
    simp only [sub_self,zero_mul] at h
    linarith
  have hB : eval b r = -b^3 := by
    have h := eval_triplePoint a b 0 b
    simp only [sub_self,mul_zero,zero_mul] at h
    linarith
  have hdA : eval a d = 0 := by simp [d,eval_pairDirection]
  have hdB : eval b d = 0 := by simp [d,eval_pairDirection]
  have hqA : eval a q = -a^3 := by
    rw [← sampleForm_apply]
    change sampleForm a (r + z • d) = _
    rw [map_add,map_smul,sampleForm_apply,sampleForm_apply,hA,hdA,smul_zero,add_zero]
  have hqB : eval b q = -b^3 := by
    rw [← sampleForm_apply]
    change sampleForm b (r + z • d) = _
    rw [map_add,map_smul,sampleForm_apply,sampleForm_apply,hB,hdB,smul_zero,add_zero]
  have hqC : cutValue m q = 1 := by
    rw [← cutForm_apply]
    change cutForm m (r + z • d) = _
    rw [map_add,map_smul,cutForm_apply,cutForm_apply,smul_eq_mul]
    change cutValue m r + ((1-cutValue m r)/cutValue m d)*cutValue m d = 1
    rw [div_mul_cancel₀ _ hCut]
    ring
  refine ⟨q,⟨hqA,hqB,hqC⟩,fun p hp => ?_⟩
  have hpA : eval a (p-q) = 0 := by
    rw [← sampleForm_apply,map_sub,sampleForm_apply,sampleForm_apply,hp.1,hqA,sub_self]
  have hpB : eval b (p-q) = 0 := by
    rw [← sampleForm_apply,map_sub,sampleForm_apply,sampleForm_apply,hp.2.1,hqB,sub_self]
  have hpC : cutValue m (p-q) = 0 := by
    rw [← cutForm_apply,map_sub,cutForm_apply,cutForm_apply,hp.2.2,hqC,sub_self]
  have he := eq_smul_pairDirection hab hpA hpB
  rw [he,← cutForm_apply,map_smul,cutForm_apply,smul_eq_mul] at hpC
  have hzero : (p-q) 2 = 0 := (mul_eq_zero.mp hpC).resolve_right hCut
  exact sub_eq_zero.mp (by rw [he,hzero,zero_smul])

end SpatialMomentNormals
