import ArrangementFacetMinima
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace ArrangementIncidence

/-- If exactly three inequalities are active, their possible minimizing
facets are determined by how many of the three associated edges go up. -/
theorem card_face_starts {ι : Type*} [DecidableEq ι] [Fintype ι]
    (hThree : Fintype.card ι = 3) (U : Finset ι) :
    ((Finset.univ : Finset ι).filter (fun i => (Finset.univ.erase i) ⊆ U)).card =
      if U.card=3 then 3 else if U.card=2 then 1 else 0 := by
  classical
  let A := (Finset.univ : Finset ι)
  let down := A \ U
  let M := A.filter (fun i => A.erase i ⊆ U)
  have hA : A.card = 3 := by simpa [A] using hThree
  have hSub : U ⊆ A := Finset.subset_univ _
  have hU : U.card ≤ 3 := by simpa only [hA] using Finset.card_le_card hSub
  have hCount : down.card = 3-U.card := by
    change (A \ U).card = _
    rw [Finset.card_sdiff_of_subset hSub,hA]
  have hMem (i : ι) : i ∈ M ↔ down ⊆ {i} := by
    simp only [M,A,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h j hj
      have hk := Finset.mem_sdiff.mp hj
      apply Finset.mem_singleton.mpr
      by_contra he
      exact hk.2 (h (Finset.mem_erase.mpr ⟨he,hk.1⟩))
    · intro h j hj
      by_contra he
      have hJ := Finset.mem_erase.mp hj
      exact hJ.1 (Finset.mem_singleton.mp (h (Finset.mem_sdiff.mpr ⟨hJ.2,he⟩)))
  change M.card = _
  by_cases hall : U.card=3
  · have hD : down = ∅ := Finset.card_eq_zero.mp (by omega)
    have he : M=A := by
      ext i
      rw [hMem,hD]
      simp [A]
    rw [he,hA,ite_eq_left hall]
  · rw [ite_eq_right hall]
    by_cases hone : U.card=2
    · obtain ⟨j,hJ⟩ := Finset.card_eq_one.mp (show down.card=1 by omega)
      have he : M={j} := by
        ext i
        rw [hMem,hJ]
        simp [eq_comm]
      rw [he,Finset.card_singleton,ite_eq_left hone]
    · have hEmpty : M=∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        have hCardLe := Finset.card_le_card ((hMem i).mp hi)
        rw [Finset.card_singleton] at hCardLe
        omega
      rw [hEmpty,Finset.card_empty,ite_eq_right hone]

noncomputable def cellFacetIndices {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ)
    (s : Fin n → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => ∃ x : RegionVertex (region605 a b s), i ∈ activePlanes a b x.1

noncomputable def facetsStartingAt {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    {s : Fin n → Bool} (L : E605 d →ₗ[ℝ] ℝ) (x : RegionVertex (region605 a b s)) :
    Finset (Fin n) := by
  classical
  exact (activePlanes a b x.1).filter fun i =>
    ∀ y : RegionVertex (region605 a b s), i ∈ activePlanes a b y.1 → L x.1 ≤ L y.1

theorem sum_facetsStartingAt {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (s : Fin n → Bool) (L : E605 d →ₗ[ℝ] ℝ)
    (hL : Function.Injective (fun x : RegionVertex (region605 a b s) => L x.1)) :
    let _ := regionVerticesFintype hSimple s
    (∑ x : RegionVertex (region605 a b s), (facetsStartingAt L x).card) =
      (cellFacetIndices a b s).card := by
  classical
  let V := RegionVertex (region605 a b s)
  let _ : Fintype V := regionVerticesFintype hSimple s
  let starts (x : V) (i : Fin n) := i ∈ activePlanes a b x.1 ∧
    ∀ y : V, i ∈ activePlanes a b y.1 → L x.1 ≤ L y.1
  have he (x : V) : (facetsStartingAt L x).card =
      ∑ i : Fin n, if starts x i then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp only [facetsStartingAt,starts,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  have plane (i : Fin n) :
      (∑ x : V, if starts x i then 1 else 0) =
        if ∃ x : V, i ∈ activePlanes a b x.1 then 1 else 0 := by
    by_cases hExists : ∃ x : V, i ∈ activePlanes a b x.1
    · let admissible := (Finset.univ : Finset V).filter fun x => i ∈ activePlanes a b x.1
      have hAd : admissible.Nonempty := by
        obtain ⟨x,hx⟩ := hExists
        exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
      obtain ⟨p,hP,hMin⟩ := admissible.exists_min_image (fun x => L x.1) hAd
      have hp : starts p i :=
        ⟨(Finset.mem_filter.mp hP).2,
          fun y hy => hMin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)⟩
      have hUnique (x : V) (hx : starts x i) : x=p :=
        hL (le_antisymm (hx.2 p hp.1) (hp.2 x hx.1))
      rw [ite_eq_left hExists,Finset.sum_eq_single p]
      · rw [ite_eq_left hp]
      · intro x _ hxp
        exact ite_eq_right (fun hx => hxp (hUnique x hx))
      · simp
    · rw [ite_eq_right hExists]
      apply Finset.sum_eq_zero
      intro x _
      exact ite_eq_right (fun h => hExists ⟨x,h.1⟩)
  change (∑ x : V, (facetsStartingAt L x).card) = (cellFacetIndices a b s).card
  calc
    _ = ∑ x : V, ∑ i : Fin n, if starts x i then 1 else 0 :=
      Finset.sum_congr rfl (fun x _ => he x)
    _ = ∑ i : Fin n, ∑ x : V, if starts x i then 1 else 0 := Finset.sum_comm
    _ = ∑ i : Fin n, if ∃ x : V, i ∈ activePlanes a b x.1 then 1 else 0 :=
      Finset.sum_congr rfl (fun i _ => plane i)
    _ = _ := by
      rw [← Finset.card_filter]
      congr 1
      ext i
      simp only [cellFacetIndices,Finset.mem_filter,Finset.mem_univ,true_and]
      rfl

end ArrangementIncidence
