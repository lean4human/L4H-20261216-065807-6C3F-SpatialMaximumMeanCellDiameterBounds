import SpatialThreeGapVertices

namespace SpatialMomentNormals

def labelPlane (m : ℕ) : Fin (m+1) ↪ ℕ where
  toFun i := i.val + 1
  inj' := by
    intro i j h
    apply Fin.ext
    exact Nat.add_right_cancel h

theorem sample_root_iff (A B C k : ℕ) :
    eval (k : ℝ) (triplePoint A B C) = -(k : ℝ)^3 ↔ k = A ∨ k = B ∨ k = C := by
  have hFactor := eval_triplePoint (A : ℝ) (B : ℝ) (C : ℝ) k
  have hEq : eval (k : ℝ) (triplePoint A B C) = -(k : ℝ)^3 ↔
      (k : ℝ)^3 + eval (k : ℝ) (triplePoint A B C) = 0 := by
    constructor <;> intro he <;> linarith
  rw [hEq,hFactor]
  simp [mul_eq_zero,sub_eq_zero,or_assoc]

private theorem labels_activePlanes_triplePoint {m A B C : ℕ}
    (hA : 1 ≤ A ∧ A ≤ m) (hB : 1 ≤ B ∧ B ≤ m) (hC : 1 ≤ C ∧ C ≤ m) :
    (ArrangementIncidence.activePlanes (arrangementForms m) (arrangementOffsets m)
      (triplePoint A B C)).map (labelPlane m) = {A,B,C} := by
  classical
  let p := triplePoint (A : ℝ) (B : ℝ) (C : ℝ)
  have hCut : cutValue m p < 0 := cutValue_triplePoint_lt_zero
    ⟨by exact_mod_cast hA.1,by exact_mod_cast hA.2⟩
    ⟨by exact_mod_cast hB.1,by exact_mod_cast hB.2⟩
    ⟨by exact_mod_cast hC.1,by exact_mod_cast hC.2⟩
  ext k
  simp only [Finset.mem_map,Finset.mem_insert,Finset.mem_singleton,
    ArrangementIncidence.mem_activePlanes]
  change (∃ i, arrangementForms m i p = arrangementOffsets m i ∧ labelPlane m i = k) ↔ _
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
    · change sampleIndex j = A ∨ sampleIndex j = B ∨ sampleIndex j = C
      exact (sample_root_iff A B C (sampleIndex j)).mp (by simpa using hi)
    · have he : cutValue m p = 1 := by simpa using hi
      linarith
  · intro hk
    have hlo : 1 ≤ k := by omega
    have hhi : k ≤ m := by omega
    let i : Fin m := ⟨k-1,by omega⟩
    have hIndex : sampleIndex i = k := by change k-1+1 = k; omega
    refine ⟨i.castSucc,?_,hIndex⟩
    simpa [hIndex] using (sample_root_iff A B C k).mpr hk

/-- For two chamber vertices, sharing two integer roots is exactly the
adjacency relation in the geometric graph. -/
theorem triplePoint_edge_iff {m A B C D E F : ℕ} {s : Fin (m+1) → Bool}
    (hA : 1 ≤ A ∧ A ≤ m) (hB : 1 ≤ B ∧ B ≤ m) (hC : 1 ≤ C ∧ C ≤ m)
    (hD : 1 ≤ D ∧ D ≤ m) (hE : 1 ≤ E ∧ E ≤ m) (hF : 1 ≤ F ∧ F ≤ m)
    (hx : vertex605 (region605 (arrangementForms m) (arrangementOffsets m) s)
      (triplePoint A B C))
    (hy : vertex605 (region605 (arrangementForms m) (arrangementOffsets m) s)
      (triplePoint D E F)) :
    edge605 (region605 (arrangementForms m) (arrangementOffsets m) s)
      (triplePoint A B C) (triplePoint D E F) ↔
      (({A,B,C} : Finset ℕ) ∩ {D,E,F}).card = 2 := by
  rw [ArrangementIncidence.edge_iff_card_common_activePlanes (arrangement_simple m) hx hy]
  have hMap := Finset.card_map (s :=
    ArrangementIncidence.activePlanes (arrangementForms m) (arrangementOffsets m) (triplePoint A B C) ∩
    ArrangementIncidence.activePlanes (arrangementForms m) (arrangementOffsets m) (triplePoint D E F))
    (labelPlane m)
  rw [Finset.map_inter,labels_activePlanes_triplePoint hA hB hC,
    labels_activePlanes_triplePoint hD hE hF] at hMap
  omega

end SpatialMomentNormals
