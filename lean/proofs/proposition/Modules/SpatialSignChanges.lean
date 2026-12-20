import SpatialBoundedSide

namespace SpatialMomentNormals

def sampleSign (m : ℕ) (s : Fin (m+1) → Bool) (k : ℕ) : Bool :=
  if h : 1 ≤ k ∧ k ≤ m then s (⟨k-1,by omega⟩ : Fin m).castSucc else false

theorem sampleSign_at_index {m : ℕ} (s : Fin (m+1) → Bool) (j : Fin m) :
    sampleSign m s (sampleIndex j) = s j.castSucc := by
  have h := sampleIndex_bounds j
  simp only [sampleSign,dite_eq_left h]
  congr

def sampleToggles (m : ℕ) (s : Fin (m+1) → Bool) : Finset ℕ :=
  (Finset.Ico 1 m).filter (fun k => sampleSign m s k ≠ sampleSign m s (k+1))

@[simp] theorem mem_sampleToggles {m k : ℕ} {s : Fin (m+1) → Bool} :
    k ∈ sampleToggles m s ↔ 1 ≤ k ∧ k < m ∧ sampleSign m s k ≠ sampleSign m s (k+1) := by
  simp [sampleToggles,Finset.mem_Ico,and_assoc]

theorem sampleSign_true_iff {m : ℕ} {s : Fin (m+1) → Bool} {p : Coefficients}
    (hStrict : ∀ i, if s i then arrangementForms m i p < arrangementOffsets m i
      else arrangementOffsets m i < arrangementForms m i p)
    {k : ℕ} (hK : 1 ≤ k ∧ k ≤ m) :
    sampleSign m s k = true ↔ (k : ℝ)^3+eval k p < 0 := by
  let j : Fin m := ⟨k-1,by omega⟩
  have hj : sampleIndex j=k := by change k-1+1=k; omega
  have hSign : sampleSign m s k = s j.castSucc := by rw [← hj,sampleSign_at_index]
  have h := hStrict j.castSucc
  simp only [arrangementForms_old,arrangementOffsets_old,hj,← hSign] at h
  cases he : sampleSign m s k <;> simp [he] at h ⊢ <;> linarith

theorem sampleSign_false_iff {m : ℕ} {s : Fin (m+1) → Bool} {p : Coefficients}
    (hStrict : ∀ i, if s i then arrangementForms m i p < arrangementOffsets m i
      else arrangementOffsets m i < arrangementForms m i p)
    {k : ℕ} (hK : 1 ≤ k ∧ k ≤ m) :
    sampleSign m s k = false ↔ 0 < (k : ℝ)^3+eval k p := by
  let j : Fin m := ⟨k-1,by omega⟩
  have hj : sampleIndex j=k := by change k-1+1=k; omega
  have hSign : sampleSign m s k = s j.castSucc := by rw [← hj,sampleSign_at_index]
  have h := hStrict j.castSucc
  simp only [arrangementForms_old,arrangementOffsets_old,hj,← hSign] at h
  cases he : sampleSign m s k <;> simp [he] at h ⊢ <;> linarith

theorem root_in_toggle_gap {m : ℕ} {s : Fin (m+1) → Bool} {p : Coefficients}
    (hStrict : ∀ i, if s i then arrangementForms m i p < arrangementOffsets m i
      else arrangementOffsets m i < arrangementForms m i p)
    {k : ℕ} (hk : k ∈ sampleToggles m s) :
    ∃ r : ℝ, (k : ℝ) < r ∧ r < (k : ℝ)+1 ∧ r^3+eval r p = 0 := by
  obtain ⟨hLo,hHi,hNe⟩ := mem_sampleToggles.mp hk
  have hK : 1 ≤ k ∧ k ≤ m := by omega
  have hK' : 1 ≤ k+1 ∧ k+1 ≤ m := by omega
  let f (t : ℝ) := t^3+eval t p
  have hF : Continuous f := by unfold f eval; fun_prop
  apply root_between hF (show (k : ℝ) < (k : ℝ)+1 by linarith)
  cases hFirst : sampleSign m s k
  · have hNext : sampleSign m s (k+1)=true := by
      cases he : sampleSign m s (k+1)
      · exact (hNe (hFirst.trans he.symm)).elim
      · rfl
    exact Or.inr ⟨(sampleSign_false_iff hStrict hK).mp hFirst,
      by simpa [f] using (sampleSign_true_iff hStrict hK').mp hNext⟩
  · have hNext : sampleSign m s (k+1)=false := by
      cases he : sampleSign m s (k+1)
      · rfl
      · exact (hNe (hFirst.trans he.symm)).elim
    exact Or.inl ⟨(sampleSign_true_iff hStrict hK).mp hFirst,
      by simpa [f] using (sampleSign_false_iff hStrict hK').mp hNext⟩

theorem sampleToggles_card_le_three {m : ℕ} {s : Fin (m+1) → Bool}
    (hS : s ∈ cells605 (arrangementForms m) (arrangementOffsets m)) :
    (sampleToggles m s).card ≤ 3 := by
  simp only [cells605,Finset.mem_filter,Finset.mem_univ,true_and] at hS
  obtain ⟨⟨p,hP⟩,_⟩ := hS
  by_contra! hBig
  obtain ⟨T,hT,hCard⟩ := Finset.exists_subset_card_eq (show 4 ≤ (sampleToggles m s).card by omega)
  let e := T.orderEmbOfFin hCard
  have hEdge (i : Fin 4) : e i ∈ sampleToggles m s := hT (Finset.orderEmbOfFin_mem _ _ _)
  obtain ⟨a,haL,haR,ha⟩ := root_in_toggle_gap hP (hEdge 0)
  obtain ⟨b,hbL,hbR,hb⟩ := root_in_toggle_gap hP (hEdge 1)
  obtain ⟨c,hcL,hcR,hc⟩ := root_in_toggle_gap hP (hEdge 2)
  obtain ⟨d,hdL,hdR,hd⟩ := root_in_toggle_gap hP (hEdge 3)
  have h01 : (e 0 : ℝ)+1 ≤ e 1 := by exact_mod_cast (e.strictMono (by decide : (0 : Fin 4) < 1))
  have h12 : (e 1 : ℝ)+1 ≤ e 2 := by exact_mod_cast (e.strictMono (by decide : (1 : Fin 4) < 2))
  have h23 : (e 2 : ℝ)+1 ≤ e 3 := by exact_mod_cast (e.strictMono (by decide : (2 : Fin 4) < 3))
  have hab : a < b := by linarith
  have hbc : b < c := by linarith
  have hcd : c < d := by linarith
  have hP₀ := eq_triplePoint_of_roots hab hbc ha hb hc
  have hFact := eval_triplePoint a b c d
  rw [← hP₀,hd] at hFact
  have hPos := mul_pos (mul_pos (sub_pos.mpr (hab.trans (hbc.trans hcd)))
    (sub_pos.mpr (hbc.trans hcd))) (sub_pos.mpr hcd)
  linarith

end SpatialMomentNormals
