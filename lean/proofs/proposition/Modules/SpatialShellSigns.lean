import SpatialShellCell

namespace SpatialMomentNormals

/-- An intersection of three sample planes lies above all the sample
planes exactly when it uses sample one and a consecutive pair. -/
theorem shell_old_sample_signs_iff {m a b c : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (hc : c ≤ m) :
    (∀ k : ℕ, 1 ≤ k → k ≤ m → -(k : ℝ)^3 ≤ eval k (triplePoint a b c)) ↔
      a = 1 ∧ c = b+1 := by
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hbcR : (b : ℝ) < c := by exact_mod_cast hbc
  have hSign (k : ℕ) : eval (k : ℝ) (triplePoint a b c) < -(k : ℝ)^3 ↔
      k < a ∨ b < k ∧ k < c := by
    have h := old_vertex_negative_iff (x := (k : ℝ)) habR hbcR
    exact_mod_cast h
  constructor
  · intro h
    constructor
    · by_contra hA
      have hLt := (hSign 1).mpr (Or.inl (by omega))
      exact hLt.not_ge (h 1 (by omega) (by omega))
    · by_contra hC
      have hLt := (hSign (b+1)).mpr (Or.inr ⟨by omega,by omega⟩)
      exact hLt.not_ge (h (b+1) (by omega) (by omega))
  · rintro ⟨hA,hC⟩ k hk _
    apply le_of_not_gt
    intro hNeg
    have := (hSign k).mp hNeg
    omega

theorem cut_sample_negative_iff {m a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ m)
    {q : Coefficients} (hCut : cutValue m q = 1)
    (hA : eval a q = -(a : ℝ)^3) (hB : eval b q = -(b : ℝ)^3)
    (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ m) :
    eval (k : ℝ) q < -(k : ℝ)^3 ↔ ¬ (a = 1 ∧ b = m) ∧ a < k ∧ k < b := by
  obtain ⟨p,hP,hPA,hPB,hSigns⟩ := cut_vertex_negative_iff ha hab hb
  have hn : cutValue m (pairDirection a b) ≠ 0 := by
    have h := cutValue_pairDirection_sign ha hab hb
    split at h
    · rw [h]
      norm_num
    · exact h.ne'
  have hne : (a : ℝ) ≠ b := by
    exact ne_of_lt (by exact_mod_cast hab)
  obtain ⟨r,_,hUnique⟩ := find_cut_triple_intersection hne hn
  have hSame := (hUnique q ⟨hA,hB,hCut⟩).trans (hUnique p ⟨hPA,hPB,hP⟩).symm
  rw [hSame]
  have h := hSigns k (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  exact_mod_cast h

/-- A cut vertex lies above all sample planes exactly when its two
sample planes are consecutive or form the global endpoint pair. -/
theorem shell_cut_sample_signs_iff {m a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ m)
    {q : Coefficients} (hCut : cutValue m q = 1)
    (hA : eval a q = -(a : ℝ)^3) (hB : eval b q = -(b : ℝ)^3) :
    (∀ k : ℕ, 1 ≤ k → k ≤ m → -(k : ℝ)^3 ≤ eval k q) ↔
      b = a+1 ∨ (a = 1 ∧ b = m) := by
  have hSign := cut_sample_negative_iff ha hab hb hCut hA hB
  constructor
  · intro hx
    by_cases he : a = 1 ∧ b = m
    · exact Or.inr he
    · left
      by_contra hGap
      have hL : 1 ≤ a+1 := by omega
      have hM : a+1 ≤ m := by omega
      have hNeg := (hSign (a+1) hL hM).mpr ⟨he,by omega,by omega⟩
      exact hNeg.not_ge (hx (a+1) hL hM)
  · intro hCases k hlo hhi
    apply le_of_not_gt
    intro hNeg
    have h := (hSign k hlo hhi).mp hNeg
    rcases hCases with he | he
    · omega
    · exact h.1 he

end SpatialMomentNormals
