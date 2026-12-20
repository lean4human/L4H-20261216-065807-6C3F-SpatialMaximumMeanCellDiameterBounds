import ArrangementDiameterBound
import SpatialArrangement

namespace ArrangementIncidence

private theorem sum_diam_le {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) :
    (∑ s ∈ cells605 a b, diam605 (region605 a b s)) ≤ 2^n * (n.choose d - 1) := by
  calc
    _ ≤ ∑ _s ∈ cells605 a b, (n.choose d - 1) :=
      Finset.sum_le_sum (fun s _ => diam_le_choose_sub_one hSimple s)
    _ = (cells605 a b).card * (n.choose d - 1) := by simp
    _ ≤ 2^n * (n.choose d - 1) := by
      apply Nat.mul_le_mul_right
      simpa [Fintype.card_fun] using (cells605 a b).card_le_univ

/-- The maximum average is attained whenever at least one simple
arrangement exists. The possible numerators and denominators are integers
in finite intervals depending only on the dimension and plane count. -/
theorem exists_maximum_of_simple {d n : ℕ} (hExists : ∃ (a : Forms605 d n)
    (b : Fin n → ℝ), simple605 a b) :
    ∃ u : ℝ, maximum605 d n u := by
  classical
  let values : Set ℝ := {u | ∃ (a : Forms605 d n) (b : Fin n → ℝ),
    simple605 a b ∧ avg605 a b = u}
  let box := (Finset.Iic (2^n * (n.choose d - 1))).product (Finset.Iic (2^n))
  let ratio (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) / p.2
  have hSub : values ⊆ ratio '' (box : Set (ℕ × ℕ)) := by
    rintro u ⟨a,b,hSimple,rfl⟩
    let p := (∑ s ∈ cells605 a b, diam605 (region605 a b s), (cells605 a b).card)
    refine ⟨p,?_,?_⟩
    · apply Finset.mem_product.mpr
      constructor
      · exact Finset.mem_Iic.mpr (sum_diam_le hSimple)
      · apply Finset.mem_Iic.mpr
        simpa [Fintype.card_fun] using (cells605 a b).card_le_univ
    · simp [ratio,p,avg605,Nat.cast_sum]
  have hFinite := (box.finite_toSet.image ratio).subset hSub
  let table := hFinite.toFinset
  have hTable : table.Nonempty := by
    obtain ⟨a,b,hSimple⟩ := hExists
    exact ⟨avg605 a b,hFinite.mem_toFinset.mpr ⟨a,b,hSimple,rfl⟩⟩
  let u := table.max' hTable
  have hu : u ∈ values := hFinite.mem_toFinset.mp (Finset.max'_mem table hTable)
  exact ⟨u,fun a b hSimple => table.le_max' (avg605 a b)
    (hFinite.mem_toFinset.mpr ⟨a,b,hSimple,rfl⟩),hu⟩

theorem spatial_maximum_attained {n : ℕ} (hn : 0 < n) :
    ∃ u : ℝ, maximum605 3 n u := by
  cases n with
  | zero => omega
  | succ m =>
    exact exists_maximum_of_simple ⟨SpatialMomentNormals.arrangementForms m,
      SpatialMomentNormals.arrangementOffsets m,SpatialMomentNormals.arrangement_simple m⟩

end ArrangementIncidence
