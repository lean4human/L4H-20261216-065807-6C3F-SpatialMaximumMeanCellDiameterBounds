import SpatialSignChanges

namespace SpatialMomentNormals

private theorem sign_eq_between {m : ℕ} {s : Fin (m+1) → Bool} {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ m)
    (hNone : ∀ k, a ≤ k → k < b → k ∉ sampleToggles m s) :
    sampleSign m s b = sampleSign m s a := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hSame : a = b+1
    · rw [hSame]
    · have hBefore := ih (by omega) (by omega) (fun k hk hK => hNone k hk (by omega))
      have hStep : sampleSign m s b = sampleSign m s (b+1) := by
        by_contra hNe
        exact hNone b (by omega) (by omega) (mem_sampleToggles.mpr ⟨by omega,by omega,hNe⟩)
      exact hStep.symm.trans hBefore

private theorem sign_toggled {m a : ℕ} {s : Fin (m+1) → Bool} (ha : a ∈ sampleToggles m s) :
    sampleSign m s (a+1) = !sampleSign m s a := by
  have h := (mem_sampleToggles.mp ha).2.2
  cases hA : sampleSign m s a <;> cases hB : sampleSign m s (a+1) <;> simp_all

private theorem two_toggles_sorted {T : Finset ℕ} (hT : T.card = 2) :
    ∃ a b : ℕ, a < b ∧ T = {a,b} := by
  obtain ⟨i,j,hne,hEq⟩ := Finset.card_eq_two.mp hT
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i,j,h,hEq⟩
  · exact ⟨j,i,h,hEq.trans (Finset.pair_comm _ _)⟩

private theorem signs_with_three_toggles {m : ℕ} {s : Fin (m+1) → Bool}
    (hS : s ∈ cells605 (arrangementForms m) (arrangementOffsets m))
    (hT : (sampleToggles m s).card = 3) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧ c < m ∧ ∀ k, 1 ≤ k → k ≤ m →
      sampleSign m s k = decide (k≤a ∨ b<k ∧ k≤c) := by
  simp only [cells605,Finset.mem_filter,Finset.mem_univ,true_and] at hS
  obtain ⟨⟨p,hP⟩,_⟩ := hS
  let e := (sampleToggles m s).orderEmbOfFin hT
  have hMem (i : Fin 3) : e i ∈ sampleToggles m s := Finset.orderEmbOfFin_mem _ _ _
  have hG (i : Fin 3) : 1 ≤ e i ∧ e i < m := ⟨(mem_sampleToggles.mp (hMem i)).1,
    (mem_sampleToggles.mp (hMem i)).2.1⟩
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  have h01R : (e 0 : ℝ)+1 ≤ e 1 := by exact_mod_cast h01
  have h12R : (e 1 : ℝ)+1 ≤ e 2 := by exact_mod_cast h12
  obtain ⟨A,hAL,hAR,hA⟩ := root_in_toggle_gap hP (hMem 0)
  obtain ⟨B,hBL,hBR,hB⟩ := root_in_toggle_gap hP (hMem 1)
  obtain ⟨C,hCL,hCR,hC⟩ := root_in_toggle_gap hP (hMem 2)
  have hAB : A < B := by linarith
  have hBC : B < C := by linarith
  have hp := eq_triplePoint_of_roots hAB hBC hA hB hC
  have lt_left {a k : ℕ} {v : ℝ} (hL : (a : ℝ) < v) (hR : v < (a : ℝ)+1) :
      (k : ℝ) < v ↔ k ≤ a := by
    constructor
    · intro h
      by_contra! he
      have h' : (a : ℝ)+1 ≤ k := by exact_mod_cast he
      linarith
    · intro h
      have h' : (k : ℝ) ≤ a := by exact_mod_cast h
      linarith
  have rt_right {a k : ℕ} {v : ℝ} (hL : (a : ℝ) < v) (hR : v < (a : ℝ)+1) :
      v < (k : ℝ) ↔ a < k := by
    constructor
    · intro h
      by_contra! he
      have h' : (k : ℝ) ≤ a := by exact_mod_cast he
      linarith
    · intro h
      have h' : (a : ℝ)+1 ≤ k := by exact_mod_cast h
      linarith
  refine ⟨e 0,e 1,e 2,(hG 0).1,h01,h12,(hG 2).2,?_⟩
  intro k hk hm
  have hVal := sampleSign_true_iff hP ⟨hk,hm⟩
  rw [hp] at hVal
  have hCompare : (k : ℝ)^3+eval k (triplePoint A B C) < 0 ↔
      eval k (triplePoint A B C) < -(k : ℝ)^3 := by constructor <;> intro h <;> linarith
  rw [hCompare,old_vertex_negative_iff hAB hBC,lt_left hAL hAR,rt_right hBL hBR,lt_left hCL hCR] at hVal
  by_cases hPattern : k≤e 0 ∨ e 1<k ∧ k≤e 2
  · simpa [hPattern] using hVal.mpr hPattern
  · simpa [hPattern] using Bool.eq_false_iff.mpr (fun he => hPattern (hVal.mp he))

theorem sample_sign_patterns {m : ℕ} {s : Fin (m+1) → Bool}
    (hS : s ∈ cells605 (arrangementForms m) (arrangementOffsets m)) :
    (∃ t : Bool, ∀ k, 1 ≤ k → k ≤ m → sampleSign m s k = t) ∨
    (∃ a : ℕ, ∃ t : Bool, 1 ≤ a ∧ a < m ∧ ∀ k, 1 ≤ k → k ≤ m →
      sampleSign m s k = if k≤a then t else !t) ∨
    (∃ a b : ℕ, ∃ t : Bool, 1 ≤ a ∧ a < b ∧ b < m ∧ ∀ k, 1 ≤ k → k ≤ m →
      sampleSign m s k = if a<k ∧ k≤b then !t else t) ∨
    (∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧ c < m ∧ ∀ k, 1 ≤ k → k ≤ m →
      sampleSign m s k = decide (k≤a ∨ b<k ∧ k≤c)) := by
  let T := sampleToggles m s
  have hLe : T.card ≤ 3 := sampleToggles_card_le_three hS
  interval_cases hT : T.card
  · left
    have he : T = ∅ := Finset.card_eq_zero.mp hT
    exact ⟨sampleSign m s 1,fun k hk hkm =>
      sign_eq_between le_rfl hk hkm (fun _ _ _ => by simp [← show T = sampleToggles m s from rfl,he])⟩
  · right; left
    obtain ⟨a,he⟩ := Finset.card_eq_one.mp hT
    have hA : a ∈ sampleToggles m s := show a ∈ T from by rw [he]; simp
    have ha := mem_sampleToggles.mp hA
    have hBase : sampleSign m s a = sampleSign m s 1 :=
      sign_eq_between le_rfl ha.1 ha.2.1.le (fun j _ hj => by
        change j ∉ T
        rw [he,Finset.mem_singleton]
        omega)
    have hAfter := sign_toggled hA
    refine ⟨a,sampleSign m s 1,ha.1,ha.2.1,fun k hk hkm => ?_⟩
    by_cases heK : k ≤ a
    · rw [ite_eq_left heK]
      exact sign_eq_between le_rfl hk hkm (fun j _ hj => by
        change j ∉ T
        rw [he,Finset.mem_singleton]
        omega)
    · rw [ite_eq_right heK,← hBase,← hAfter]
      exact sign_eq_between (by omega) (by omega) hkm (fun j hj _ => by
        change j ∉ T
        rw [he,Finset.mem_singleton]
        omega)
  · right; right; left
    obtain ⟨a,b,hab,he⟩ := two_toggles_sorted hT
    have hA : a ∈ sampleToggles m s := show a ∈ T from by rw [he]; simp
    have hB : b ∈ sampleToggles m s := show b ∈ T from by rw [he]; simp
    have ha := mem_sampleToggles.mp hA
    have hb := mem_sampleToggles.mp hB
    have hBase : sampleSign m s a = sampleSign m s 1 :=
      sign_eq_between le_rfl ha.1 ha.2.1.le (fun j _ hj => by
        change j ∉ T
        rw [he]
        simp only [Finset.mem_insert,Finset.mem_singleton]
        omega)
    have hMid : sampleSign m s b = sampleSign m s (a+1) :=
      sign_eq_between (by omega) (by omega) hb.2.1.le (fun j hj hj' => by
        change j ∉ T
        rw [he]
        simp only [Finset.mem_insert,Finset.mem_singleton]
        omega)
    have hAfterA : sampleSign m s (a+1) = !sampleSign m s 1 := by rw [sign_toggled hA,hBase]
    have hAfterB : sampleSign m s (b+1) = sampleSign m s 1 := by
      rw [sign_toggled hB,hMid,hAfterA,Bool.not_not]
    refine ⟨a,b,sampleSign m s 1,ha.1,hab,hb.2.1,fun k hk hkm => ?_⟩
    by_cases hIn : a<k ∧ k≤b
    · rw [ite_eq_left hIn,← hAfterA]
      exact sign_eq_between (by omega) (by omega) hkm (fun j hj hj' => by
        change j ∉ T
        rw [he]
        simp only [Finset.mem_insert,Finset.mem_singleton]
        omega)
    · rw [ite_eq_right hIn]
      by_cases hkA : k ≤ a
      · exact sign_eq_between le_rfl hk hkm (fun j _ hj => by
          change j ∉ T
          rw [he]
          simp only [Finset.mem_insert,Finset.mem_singleton]
          omega)
      · rw [← hAfterB]
        exact sign_eq_between (by omega) (by omega) hkm (fun j hj _ => by
          change j ∉ T
          rw [he]
          simp only [Finset.mem_insert,Finset.mem_singleton]
          omega)
  · exact Or.inr (Or.inr (Or.inr (signs_with_three_toggles hS hT)))

end SpatialMomentNormals
