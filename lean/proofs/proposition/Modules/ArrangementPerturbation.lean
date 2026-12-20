import ArrangementImprovingEdges
import ArrangementVertexCount

namespace ArrangementIncidence

/-- A vertex is the unique maximizer of the sum of the negatives of its
inward active normals. -/
theorem exists_vertex_exposing_form {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} {x : E605 d}
    (hx : vertex605 (region605 a b s) x) :
    ∃ L : E605 d →ₗ[ℝ] ℝ, ∀ y ∈ region605 a b s, y ≠ x → L y < L x := by
  let T := activePlanes a b x
  have hCard : T.card = d := ((vertex_iff_card_activePlanes hSimple s x).mp hx).2
  let L : E605 d →ₗ[ℝ] ℝ := ∑ i ∈ T, -inwardForm a s i
  refine ⟨L,fun y hy hNe => ?_⟩
  have hy₀ := (mem_region_iff_inward a b s y).mp hy
  have hX (i : Fin n) (hi : i ∈ T) : inwardForm a s i x = inwardOffset b s i :=
    (inward_tight_iff a b s x i).mpr ((mem_activePlanes a b x i).mp hi)
  have ordered (i : Fin n) (hi : i ∈ T) : (-inwardForm a s i) y ≤ (-inwardForm a s i) x := by
    simp only [LinearMap.neg_apply,hX i hi]
    exact neg_le_neg (hy₀ i)
  obtain ⟨i,hi,hLt⟩ : ∃ i ∈ T, (-inwardForm a s i) y < (-inwardForm a s i) x := by
    by_contra! h
    obtain ⟨p,_,hUnique⟩ := hSimple.2.1 T hCard
    have hY : ∀ i ∈ T, a i y = b i := by
      intro i hi
      have he := le_antisymm (ordered i hi) (h i hi)
      have hIn : inwardForm a s i y = inwardOffset b s i := by
        simpa only [LinearMap.neg_apply,neg_inj,hX i hi] using he
      exact (inward_tight_iff a b s y i).mp hIn
    exact hNe ((hUnique y hY).trans (hUnique x (fun i hi => (mem_activePlanes a b x i).mp hi)).symm)
  simp only [L,LinearMap.sum_apply]
  exact Finset.sum_lt_sum ordered ⟨i,hi,hLt⟩

/-- On the finite vertex set, a positive multiple of one form can be
combined with another while preserving every strict comparison of the first. -/
theorem exists_linear_perturbation {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (s : Fin n → Bool) (F G : E605 d →ₗ[ℝ] ℝ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ x y, vertex605 (region605 a b s) x → vertex605 (region605 a b s) y →
        F x < F y → (M • F + G) x < (M • F + G) y := by
  let V := {x : E605 d // vertex605 (region605 a b s) x}
  let _ : Fintype V := regionVerticesFintype hSimple s
  let weight (p : V × V) : ℝ := |G p.1-G p.2|/|F p.1-F p.2|
  let total := ∑ p : V × V, weight p
  have hw (p : V × V) : 0 ≤ weight p := by unfold weight; positivity
  have hSum : 0 ≤ total := Finset.sum_nonneg (fun p _ => hw p)
  refine ⟨total+1,by linarith,fun x y hx hy hy' => ?_⟩
  let p : V × V := (⟨y,hy⟩,⟨x,hx⟩)
  have hW : weight p ≤ total := Finset.single_le_sum (f := weight) (fun q _ => hw q) (Finset.mem_univ p)
  have hTerm : |G y-G x| < (total+1)*(F y-F x) := by
    apply (div_lt_iff₀ (sub_pos.mpr hy')).mp
    have hP : weight p = |G y-G x|/(F y-F x) := by
      change |G y-G x|/|F y-F x| = _
      rw [abs_of_pos (sub_pos.mpr hy')]
    rw [← hP]
    linarith
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  linarith [neg_abs_le (G y-G x)]

end ArrangementIncidence
