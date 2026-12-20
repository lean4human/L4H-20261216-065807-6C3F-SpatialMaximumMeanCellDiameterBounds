import ArrangementPerturbation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace ArrangementIncidence

abbrev RegionVertex {d : ℕ} (P : Set (E605 d)) := {p : E605 d // vertex605 P p}

def regionGraph {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (s : Fin n → Bool) : SimpleGraph (RegionVertex (region605 a b s)) where
  Adj u v := edge605 (region605 a b s) u.1 v.1
  symm := ⟨fun {u v} he => by
    rw [edge_iff_card_common_activePlanes hSimple v.2 u.2,Finset.inter_comm]
    exact (edge_iff_card_common_activePlanes hSimple u.2 v.2).mp he⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The vertices above a level can reach a maximizer without going below
that level. A perturbation orders the vertices on the maximizing face. -/
theorem reachable_max_above_level {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hP : bounded605 (region605 a b s))
    (F : E605 d →ₗ[ℝ] ℝ) (level : ℝ)
    {x y : RegionVertex (region605 a b s)} (hx : level ≤ F x.1)
    (hy : ∀ z ∈ region605 a b s, F z ≤ F y.1) :
    (regionGraph hSimple s |>.induce {v : RegionVertex (region605 a b s) | level ≤ F v.1}).Reachable
      ⟨x,hx⟩ ⟨y,hx.trans (hy x.1 x.2.1)⟩ := by
  classical
  let P := region605 a b s
  let G := regionGraph hSimple s
  let above : Set (RegionVertex P) := {v | level ≤ F v.1}
  let _ : Fintype (RegionVertex P) := regionVerticesFintype hSimple s
  let _ : Fintype above := Fintype.ofFinite above
  let x' : above := ⟨x,hx⟩
  let y' : above := ⟨y,hx.trans (hy x.1 x.2.1)⟩
  let R := Finset.univ.filter fun v : above => (G.induce above).Reachable x' v
  have hR : R.Nonempty := ⟨x',Finset.mem_filter.mpr ⟨Finset.mem_univ _,SimpleGraph.Reachable.refl _⟩⟩
  obtain ⟨Q,hQ⟩ := exists_vertex_exposing_form hSimple y.2
  obtain ⟨M,hM,hPreserve⟩ := exists_linear_perturbation hSimple s F Q
  let obj : E605 d →ₗ[ℝ] ℝ := M • F + Q
  obtain ⟨u,hu,hU⟩ := R.exists_max_image (fun v => obj v.1.1) hR
  have hReach := (Finset.mem_filter.mp hu).2
  have he : u = y' := by
    by_contra hNe
    have hDifferent : u.1.1 ≠ y.1 := fun h => hNe (Subtype.ext (Subtype.ext h))
    have hF : F u.1.1 ≤ F y.1 := hy _ u.1.2.1
    have hObj : obj u.1.1 < obj y.1 := by
      simp only [obj,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      have hQlt := hQ _ u.1.2.1 hDifferent
      have hFL := mul_le_mul_of_nonneg_left hF hM.le
      linarith
    obtain ⟨z,hZ,hEdge,hImprove⟩ := exists_improving_edge hSimple hP u.1.2 y.2.1 obj hObj
    have hStep : F u.1.1 ≤ F z := by
      by_contra! hBad
      exact hImprove.not_gt (hPreserve z u.1.1 hZ u.1.2 hBad)
    let z' : above := ⟨⟨z,hZ⟩,u.2.trans hStep⟩
    have hAdj : (G.induce above).Adj u z' := hEdge
    have hZR : z' ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hReach.trans hAdj.reachable⟩
    exact hImprove.not_ge (hU _ hZR)
  change (G.induce above).Reachable x' y'
  rw [he] at hReach
  exact hReach

end ArrangementIncidence
