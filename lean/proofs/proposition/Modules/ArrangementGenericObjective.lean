import ArrangementVertexDegree

namespace ArrangementIncidence

/-- A linear form can assign distinct values to all vertices of one cell. -/
theorem exists_form_injective_on_vertices {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (s : Fin n → Bool) :
    ∃ L : E605 d →ₗ[ℝ] ℝ, Function.Injective (fun v : RegionVertex (region605 a b s) => L v.1) := by
  classical
  let V := RegionVertex (region605 a b s)
  let _ : Fintype V := regionVerticesFintype hSimple s
  have choose_form (S : Finset (V × V)) :
      ∃ L : E605 d →ₗ[ℝ] ℝ, ∀ p ∈ S, p.1 ≠ p.2 → L p.1.1 ≠ L p.2.1 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert p S hp ih =>
      obtain ⟨F,hF⟩ := ih
      by_cases hNeed : p.1 ≠ p.2 ∧ F p.1.1 = F p.2.1
      · obtain ⟨j,hj⟩ : ∃ j, p.1.1 j ≠ p.2.1 j := by
          by_contra! h
          exact hNeed.1 (Subtype.ext (funext h))
        let G : E605 d →ₗ[ℝ] ℝ := LinearMap.proj j
        obtain ⟨M,_,hPreserve⟩ := exists_linear_perturbation hSimple s F G
        refine ⟨M • F+G,fun q hq hNe => ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hq
        · simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hNeed.2]
          intro he
          exact hj (add_left_cancel he)
        · rcases lt_or_gt_of_ne (hF q hq hNe) with h | h
          · exact (hPreserve _ _ q.1.2 q.2.2 h).ne
          · exact (hPreserve _ _ q.2.2 q.1.2 h).ne'
      · refine ⟨F,fun q hq hNe => ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact fun he => hNeed ⟨hNe,he⟩
        · exact hF q hq hNe
  obtain ⟨L,hL⟩ := choose_form (Finset.univ : Finset (V × V))
  exact ⟨L,fun x y h => by_contra (fun hNe => hL (x,y) (Finset.mem_univ _) hNe h)⟩

end ArrangementIncidence
