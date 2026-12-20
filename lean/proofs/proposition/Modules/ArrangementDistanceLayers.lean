import ArrangementConnectivity
import ArrangementDiameterBound
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace ArrangementIncidence

private theorem walk_crosses_level {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (level : V → ℕ) (k : ℕ)
    (hStep : ∀ {x y}, G.Adj x y → level y ≤ level x+1)
    (hu : level u < k) (hv : k ≤ level v) :
    ∃ p : V, level p = k := by
  induction w with
  | nil => omega
  | cons ha p ih =>
    rename_i x y z
    by_cases h : level y < k
    · exact ih h hv
    · have he := hStep ha
      exact ⟨y,by omega⟩

/-- Each intermediate distance layer separates the chosen endpoints, so
it has at least as many vertices as the deletion bound. -/
theorem distance_layers_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hAvoid : ∀ (S : Finset V), S.card < k →
      ∀ (u v : {w // w ∉ S}), (G.induce {w | w ∉ S}).Reachable u v)
    (u v : V) (hPositive : 0 < G.dist u v) :
    k*(G.dist u v-1)+2 ≤ Fintype.card V := by
  classical
  let D := G.dist u v
  let layer (i : ℕ) : Finset V := Finset.univ.filter (fun w => G.dist u w=i)
  have hInterior (i : ℕ) (hi : i ∈ Finset.Ioo 0 D) : k ≤ (layer i).card := by
    have hB := Finset.mem_Ioo.mp hi
    by_contra! hSmall
    have hu : u ∉ layer i := by simp [layer,show 0 ≠ i by omega]
    have hv : v ∉ layer i := by
      have hNe : G.dist u v ≠ i := by change D ≠ i; omega
      simp [layer,hNe]
    obtain ⟨w⟩ := hAvoid (layer i) hSmall ⟨u,hu⟩ ⟨v,hv⟩
    obtain ⟨p,hP⟩ := walk_crosses_level w (fun p => G.dist u p.1) i (fun {x y} he => by
      change G.Adj x.1 y.1 at he
      have h := he.diff_dist_adj (u := u)
      omega) (by simpa using hB.1) hB.2.le
    exact p.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP⟩)
  have hZero : 1 ≤ (layer 0).card := Finset.card_pos.mpr ⟨u,by simp [layer]⟩
  have hEnd : 1 ≤ (layer D).card := Finset.card_pos.mpr ⟨v,by simp [layer,D]⟩
  let interval := insert 0 (insert D (Finset.Ioo 0 D))
  have hSum : (∑ i ∈ interval, (layer i).card) ≤ Fintype.card V := by
    simp only [layer,Finset.sum_card_fiberwise_eq_card_filter]
    exact Finset.card_le_univ _
  have hNot : 0 ∉ insert D (Finset.Ioo 0 D) := by
    intro h
    have hCases := Finset.mem_insert.mp h
    simp [Finset.mem_Ioo] at hCases
    omega
  have hEndNot : D ∉ Finset.Ioo 0 D := by simp
  change (∑ i ∈ insert 0 (insert D (Finset.Ioo 0 D)), (layer i).card) ≤ _ at hSum
  rw [Finset.sum_insert hNot,Finset.sum_insert hEndNot] at hSum
  have hCount : k*(D-1) ≤ ∑ i ∈ Finset.Ioo 0 D, (layer i).card := by
    calc
      _ = ∑ _i ∈ Finset.Ioo 0 D, k := by
        simp [Finset.sum_const,Nat.card_Ioo,Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum hInterior
  change k*(D-1)+2 ≤ _
  omega

private theorem walk_from_graph {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    {hSimple : simple605 a b} {s : Fin n → Bool} {u v : RegionVertex (region605 a b s)}
    (w : (regionGraph hSimple s).Walk u v) :
    vertexWalk (region605 a b s) u.1 v.1 w.length := by
  refine ⟨fun j => (w.getVert j).1,?_,?_,?_,?_⟩
  · exact congrArg Subtype.val w.getVert_zero
  · exact congrArg Subtype.val w.getVert_length
  · exact fun _ _ => (w.getVert _).2
  · exact fun _ h => w.adj_getVert_succ h

theorem diameter_three_mul_le_vertices {n : ℕ} {a : Forms605 3 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hCell : s ∈ cells605 a b) :
    let _ := regionVerticesFintype hSimple s
    3*diam605 (region605 a b s) ≤ Fintype.card (RegionVertex (region605 a b s))+1 := by
  classical
  let P := region605 a b s
  let V := RegionVertex P
  let _ : Fintype V := regionVerticesFintype hSimple s
  let G := regionGraph hSimple s
  have hAvoid (S : Finset V) (hS : S.card < 3) (u v : {w // w ∉ S}) :
      (G.induce {w | w ∉ S}).Reachable u v :=
    path_avoiding_fewer_than_dimension hSimple hCell S hS u.2 v.2
  have hReach (u v : V) : G.Reachable u v := by
    let keep : Set V := {w | w ∉ (∅ : Finset V)}
    have hu : u ∈ keep := by simp [keep]
    have hv : v ∈ keep := by simp [keep]
    exact (hAvoid ∅ (by simp) ⟨u,hu⟩ ⟨v,hv⟩).map (SimpleGraph.Embedding.induce keep).toHom
  have hDist (u v : V) : G.dist u v ≤ (Fintype.card V+1)/3 := by
    by_cases hZero : G.dist u v = 0
    · simp [hZero]
    · have h := distance_layers_bound G 3 hAvoid u v (by omega)
      change 3*(G.dist u v-1)+2 ≤ Fintype.card V at h
      omega
  have hBound : diam605 P ≤ (Fintype.card V+1)/3 := by
    apply Nat.sInf_le
    intro x y hx hy
    let u : V := ⟨x,hx⟩
    let v : V := ⟨y,hy⟩
    obtain ⟨w,hw⟩ := (hReach u v).exists_walk_length_eq_dist
    exact ⟨w.length,hw ▸ hDist u v,walk_from_graph w⟩
  change 3*diam605 P ≤ Fintype.card V+1
  omega

end ArrangementIncidence
