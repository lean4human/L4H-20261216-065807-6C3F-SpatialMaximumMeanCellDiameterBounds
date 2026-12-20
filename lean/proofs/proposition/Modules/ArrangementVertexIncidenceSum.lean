import ArrangementVertexChambers
import ArrangementVertexCount
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace ArrangementIncidence

private abbrev PlaneTuples (n d : ℕ) :=
  ↥((Finset.univ : Finset (Fin n)).powersetCard d)

private noncomputable def commonPoint {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : PlaneTuples n d) : E605 d :=
  Classical.choose (hSimple.2.1 T.1 (Finset.mem_powersetCard.mp T.2).2)

private theorem commonPoint_active {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : PlaneTuples n d) :
    activePlanes a b (commonPoint hSimple T) = T.1 := by
  have hCard := (Finset.mem_powersetCard.mp T.2).2
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro i hi
    exact (mem_activePlanes a b _ i).mpr ((Classical.choose_spec (hSimple.2.1 T.1 hCard)).1 i hi)
  · rw [hCard]
    exact card_activePlanes_le hSimple _

/-- The distinct intersection points of full tuples of planes. -/
noncomputable def arrangementVertices {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) : Finset (E605 d) := by
  classical
  exact (Finset.univ : Finset (PlaneTuples n d)).image (commonPoint hSimple)

theorem mem_arrangementVertices_iff {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (p : E605 d) :
    p ∈ arrangementVertices hSimple ↔ (activePlanes a b p).card = d := by
  classical
  constructor
  · intro hp
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hp
    rw [commonPoint_active]
    exact (Finset.mem_powersetCard.mp T.2).2
  · intro hCard
    let T : PlaneTuples n d :=
      ⟨activePlanes a b p, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hCard⟩⟩
    apply Finset.mem_image.mpr
    refine ⟨T, Finset.mem_univ _, ?_⟩
    exact ((Classical.choose_spec (hSimple.2.1 _ hCard)).2 p
      (fun i hi => (mem_activePlanes a b p i).mp hi)).symm

theorem card_arrangementVertices {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) : (arrangementVertices hSimple).card = n.choose d := by
  classical
  have hInj : Function.Injective (commonPoint hSimple) := by
    intro S T h
    apply Subtype.ext
    simpa only [commonPoint_active] using congrArg (activePlanes a b) h
  unfold arrangementVertices
  rw [Finset.card_image_of_injective _ hInj, Finset.card_univ]
  simp only [PlaneTuples, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Count the same vertex–chamber incidences by bounded chambers and by the
incidences at each vertex from the other chambers. -/
theorem total_vertex_incidence_eq {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) :
    (∑ s ∈ cells605 a b,
      let _ := regionVerticesFintype hSimple s
      Fintype.card {p : E605 d // vertex605 (region605 a b s) p}) +
    (∑ p ∈ arrangementVertices hSimple,
      ((vertexChambers a b p).filter fun s => s ∉ cells605 a b).card) =
    2 ^ d * n.choose d := by
  classical
  let V := arrangementVertices hSimple
  let C := cells605 a b
  let r (p : E605 d) (s : Fin n → Bool) := vertex605 (region605 a b s) p
  have hCount (s : Fin n → Bool) :
      let _ := regionVerticesFintype hSimple s
      (V.bipartiteBelow r s).card = Fintype.card {p : E605 d // r p s} := by
    intro _
    let e : ↥(V.bipartiteBelow r s) ≃ {p : E605 d // r p s} :=
      { toFun := fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
        invFun := fun p => ⟨p.1, Finset.mem_filter.mpr
          ⟨(mem_arrangementVertices_iff hSimple p.1).mpr
            ((vertex_iff_card_activePlanes hSimple s p.1).mp p.2).2, p.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_congr e, Fintype.card_coe]
  have hFilter (p : E605 d) :
      C.bipartiteAbove r p = (vertexChambers a b p).filter (· ∈ C) := by
    ext s
    simp only [Finset.mem_bipartiteAbove, Finset.mem_filter, mem_vertexChambers, r, and_comm]
  have hDouble := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r (s := V) (t := C)
  simp_rw [hFilter, hCount] at hDouble
  rw [← hDouble, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _p ∈ V, 2 ^ d := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.card_filter_add_card_filter_not]
      exact card_vertexChambers hSimple ((mem_arrangementVertices_iff hSimple p).mp hp)
    _ = _ := by simp only [Finset.sum_const, Nat.nsmul_eq_mul, V, card_arrangementVertices,
      Nat.mul_comm]

end ArrangementIncidence
