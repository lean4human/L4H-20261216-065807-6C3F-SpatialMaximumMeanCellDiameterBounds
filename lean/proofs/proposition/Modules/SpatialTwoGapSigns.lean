import SpatialTwoGapCells
import SpatialShellSigns
import SpatialThreeGapEdges

namespace SpatialMomentNormals

def twoGapSampleFits (a b k : ℕ) (x : Coefficients) : Prop :=
  if a < k ∧ k ≤ b then eval k x ≤ -(k : ℝ)^3 else -(k : ℝ)^3 ≤ eval k x

theorem mem_twoGapRegion_iff {m a b : ℕ} (p : Coefficients) :
    p ∈ region605 (arrangementForms m) (arrangementOffsets m) (twoGapSigns m a b) ↔
      cutValue m p ≤ 1 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ m → twoGapSampleFits a b k p := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · have hP := show if twoGapSigns m a b (Fin.last m) then
          arrangementForms m (Fin.last m) p ≤ arrangementOffsets m (Fin.last m)
        else arrangementOffsets m (Fin.last m) ≤ arrangementForms m (Fin.last m) p from h _
      simpa using hP
    · intro k hLo hHi
      let i : Fin m := ⟨k-1,by omega⟩
      have hK : sampleIndex i = k := by change k-1+1=k; omega
      have hi := show if twoGapSigns m a b i.castSucc then
          arrangementForms m i.castSucc p ≤ arrangementOffsets m i.castSucc
        else arrangementOffsets m i.castSucc ≤ arrangementForms m i.castSucc p from h _
      simpa [hK,twoGapSampleFits] using hi
  · rintro ⟨hP,hAll⟩ i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · have he := hAll (sampleIndex j) (sampleIndex_bounds j).1 (sampleIndex_bounds j).2
      change if twoGapSigns m a b j.castSucc then
          arrangementForms m j.castSucc p ≤ arrangementOffsets m j.castSucc
        else arrangementOffsets m j.castSucc ≤ arrangementForms m j.castSucc p
      simpa [twoGapSampleFits] using he
    · simpa using hP

private theorem twoGap_interval_iff {m a b A B : ℕ} {p : Coefficients}
    (ha : 1 ≤ a) (hab : a < b) (hb : b < m) (hA : 1 ≤ A) (hAB : A < B) (hB : B ≤ m)
    (hNeg : ∀ k : ℕ, 2 ≤ k → k ≤ m → (eval k p < -(k : ℝ)^3 ↔ A < k ∧ k < B))
    (hZero : ∀ k : ℕ, 2 ≤ k → k ≤ m → (eval k p = -(k : ℝ)^3 ↔ k = A ∨ k = B)) :
    (∀ k : ℕ, 2 ≤ k → k ≤ m → twoGapSampleFits a b k p) ↔
      (A = a ∨ A = a+1) ∧ (B = b ∨ B = b+1) := by
  constructor
  · intro h
    have bound_inside (k : ℕ) (hk : a < k ∧ k ≤ b) : A ≤ k ∧ k ≤ B := by
      have hLo : 2 ≤ k := by omega
      have hHi : k ≤ m := by omega
      have hLe : eval k p ≤ -(k : ℝ)^3 := by simpa [twoGapSampleFits,hk] using h k hLo hHi
      rcases lt_or_eq_of_le hLe with hLt | he
      · exact ⟨((hNeg k hLo hHi).mp hLt).1.le,((hNeg k hLo hHi).mp hLt).2.le⟩
      · have := (hZero k hLo hHi).mp he
        omega
    have hLeft := bound_inside (a+1) (by omega)
    have hRight := bound_inside b (by omega)
    have hAlow : a ≤ A := by
      by_contra! hLt
      have hl : 2 ≤ a := by omega
      have hLe : -(a : ℝ)^3 ≤ eval a p := by simpa [twoGapSampleFits] using h a hl (by omega)
      exact ((hNeg a hl (by omega)).mpr (by omega)).not_ge hLe
    have hBhigh : B ≤ b+1 := by
      by_contra! hLt
      have hn : ¬ (a < b+1 ∧ b+1 ≤ b) := by omega
      have hLe : -((b+1 : ℕ) : ℝ)^3 ≤ eval (b+1 : ℕ) p := by
        simpa [twoGapSampleFits,hn] using h (b+1) (by omega) (by omega)
      exact ((hNeg (b+1) (by omega) (by omega)).mpr (by omega)).not_ge hLe
    omega
  · rintro ⟨hLeft,hRight⟩ k hk hkm
    unfold twoGapSampleFits
    by_cases hInside : a < k ∧ k ≤ b
    · rw [ite_eq_left hInside]
      by_cases hEdge : k=A ∨ k=B
      · exact ((hZero k hk hkm).mpr hEdge).le
      · exact ((hNeg k hk hkm).mpr (by omega)).le
    · rw [ite_eq_right hInside]
      exact le_of_not_gt (fun hBad => hInside (by have := (hNeg k hk hkm).mp hBad; omega))

theorem twoGap_old_point_iff {m a b A B C : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b < m)
    (hA : 1 ≤ A) (hAB : A < B) (hBC : B < C) (hC : C ≤ m) :
    (∀ k : ℕ, 1 ≤ k → k ≤ m → twoGapSampleFits a b k (triplePoint A B C)) ↔
      A = 1 ∧ (B = a ∨ B = a+1) ∧ (C = b ∨ C = b+1) := by
  have hAB' : (A : ℝ) < B := by exact_mod_cast hAB
  have hBC' : (B : ℝ) < C := by exact_mod_cast hBC
  have hSign (k : ℕ) : eval k (triplePoint A B C) < -(k : ℝ)^3 ↔ k < A ∨ B < k ∧ k < C := by
    have h := old_vertex_negative_iff (x := (k : ℝ)) hAB' hBC'
    exact_mod_cast h
  have inner (hFirst : A=1) :
      (∀ k : ℕ, 2 ≤ k → k ≤ m → twoGapSampleFits a b k (triplePoint A B C)) ↔
        (B=a ∨ B=a+1) ∧ (C=b ∨ C=b+1) := by
    apply twoGap_interval_iff ha hab hb (by omega) hBC hC
    · intro k hk _
      rw [hSign]
      omega
    · intro k hk _
      rw [sample_root_iff]
      omega
  constructor
  · intro hAll
    have hFirst : A=1 := by
      by_contra hNe
      have hFit : -(1 : ℝ)^3 ≤ eval 1 (triplePoint A B C) := by
        have he : ¬ a < 1 := by omega
        simpa [twoGapSampleFits,he] using hAll 1 le_rfl (by omega)
      exact ((hSign 1).mpr (Or.inl (by omega))).not_ge (by simpa using hFit)
    exact ⟨hFirst,(inner hFirst).mp (fun k hk hkm => hAll k (by omega) hkm)⟩
  · rintro ⟨hFirst,hBounds⟩ k hk hkm
    by_cases he : k=1
    · subst k
      have hFit := (sample_root_iff A B C 1).mpr (Or.inl hFirst.symm)
      simpa [twoGapSampleFits,show ¬ a < 1 by omega] using hFit.ge
    · exact (inner hFirst).mpr hBounds k (by omega) hkm

theorem twoGap_cut_point_iff {m a b A B : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b < m)
    (hSafe : a ≠ 1 ∨ b+1 ≠ m) (hA : 1 ≤ A) (hAB : A < B) (hB : B ≤ m)
    {p : Coefficients} (hCut : cutValue m p = 1)
    (hLeft : eval A p = -(A : ℝ)^3) (hRight : eval B p = -(B : ℝ)^3)
    (hZero : ∀ k : ℕ, 1 ≤ k → k ≤ m → (eval k p = -(k : ℝ)^3 ↔ k = A ∨ k = B)) :
    (∀ k : ℕ, 1 ≤ k → k ≤ m → twoGapSampleFits a b k p) ↔
      (A = a ∨ A = a+1) ∧ (B = b ∨ B = b+1) := by
  have hSign := cut_sample_negative_iff hA hAB hB hCut hLeft hRight
  have interval (he : ¬ (A=1 ∧ B=m)) :
      (∀ k : ℕ, 2 ≤ k → k ≤ m → twoGapSampleFits a b k p) ↔
        (A=a ∨ A=a+1) ∧ (B=b ∨ B=b+1) := by
    apply twoGap_interval_iff ha hab hb hA hAB hB
    · intro k hk hkm
      rw [hSign k (by omega) hkm]
      simp [he]
    · intro k hk hkm
      exact hZero k (by omega) hkm
  constructor
  · intro hAll
    have hNe : ¬ (A=1 ∧ B=m) := by
      intro he
      have hLo : 1 ≤ a+1 := by omega
      have hHi : a+1 ≤ m := by omega
      have hLe : eval (a+1 : ℕ) p ≤ -((a+1 : ℕ) : ℝ)^3 := by
        simpa [twoGapSampleFits,show a+1 ≤ b by omega] using hAll (a+1) hLo hHi
      rcases lt_or_eq_of_le hLe with hLt | hEq
      · exact ((hSign (a+1) hLo hHi).mp hLt).1 he
      · have h := (hZero (a+1) hLo hHi).mp hEq
        omega
    exact (interval hNe).mp (fun k hk hkm => hAll k (by omega) hkm)
  · intro hBound k hk hkm
    have hne : ¬ (A=1 ∧ B=m) := by omega
    by_cases he : k=1
    · subst k
      have hLe : -(1 : ℝ)^3 ≤ eval 1 p := by
        apply le_of_not_gt
        intro hNeg
        have := (hSign 1 le_rfl hkm).mp (by simpa using hNeg)
        omega
      simpa [twoGapSampleFits,show ¬ a < 1 by omega] using hLe
    · exact (interval hne).mpr hBound k (by omega) hkm

end SpatialMomentNormals
