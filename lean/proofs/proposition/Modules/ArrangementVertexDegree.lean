import ArrangementNeighborCoordinates
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace ArrangementIncidence

theorem inter_active_eq_erase_for_neighbor {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} {x y : RegionVertex (region605 a b s)}
    (he : (regionGraph hSimple s).Adj x y) :
    ∃ i ∈ activePlanes a b x.1,
      activePlanes a b x.1 ∩ activePlanes a b y.1 = (activePlanes a b x.1).erase i := by
  let T := activePlanes a b x.1
  let U := activePlanes a b y.1
  have hT : T.card = d := ((vertex_iff_card_activePlanes hSimple s x.1).mp x.2).2
  have hC : (T ∩ U).card+1 = d := (edge_iff_card_common_activePlanes hSimple x.2 y.2).mp he
  obtain ⟨i,hi,hNot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (T ∩ U).card < T.card by omega)
  refine ⟨i,hi,?_⟩
  have hSub : T ∩ U ⊆ T.erase i := by
    intro k hk
    exact Finset.mem_erase.mpr ⟨fun h => hNot (h ▸ hk),(Finset.mem_inter.mp hk).1⟩
  apply Finset.eq_of_subset_of_card_le hSub
  rw [Finset.card_erase_of_mem hi]
  omega

noncomputable def neighborForActive {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hP : bounded605 (region605 a b s))
    (x : RegionVertex (region605 a b s)) (i : activePlanes a b x.1) :
    RegionVertex (region605 a b s) :=
  Classical.choose (existsUnique_released_neighbor hSimple hP x i.2).exists

theorem neighborForActive_inter {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hP : bounded605 (region605 a b s))
    (x : RegionVertex (region605 a b s)) (i : activePlanes a b x.1) :
    activePlanes a b x.1 ∩ activePlanes a b (neighborForActive hSimple hP x i).1 =
      (activePlanes a b x.1).erase i :=
  Classical.choose_spec (existsUnique_released_neighbor hSimple hP x i.2).exists

theorem neighborForActive_adj {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hP : bounded605 (region605 a b s))
    (x : RegionVertex (region605 a b s)) (i : activePlanes a b x.1) :
    (regionGraph hSimple s).Adj x (neighborForActive hSimple hP x i) := by
  let T := activePlanes a b x.1
  have hT : T.card = d := ((vertex_iff_card_activePlanes hSimple s x.1).mp x.2).2
  have hPos : 0 < T.card := Finset.card_pos.mpr ⟨i,i.2⟩
  apply (edge_iff_card_common_activePlanes hSimple x.2 (neighborForActive hSimple hP x i).2).mpr
  rw [neighborForActive_inter,Finset.card_erase_of_mem i.2]
  change T.card-1+1 = d
  omega

theorem eq_neighborForActive_of_inter {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hP : bounded605 (region605 a b s))
    (x y : RegionVertex (region605 a b s)) (i : activePlanes a b x.1)
    (he : activePlanes a b x.1 ∩ activePlanes a b y.1 = (activePlanes a b x.1).erase i) :
    y = neighborForActive hSimple hP x i := by
  obtain ⟨z,_,hUnique⟩ := existsUnique_released_neighbor hSimple hP x i.2
  exact (hUnique y he).trans ((hUnique _ (neighborForActive_inter hSimple hP x i)).symm)

theorem neighborForActive_injective {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hP : bounded605 (region605 a b s))
    (x : RegionVertex (region605 a b s)) :
    Function.Injective (neighborForActive hSimple hP x) := by
  intro i j h
  have hi := neighborForActive_inter hSimple hP x i
  have hj := neighborForActive_inter hSimple hP x j
  rw [h] at hi
  apply Subtype.ext
  by_contra hNe
  have hm : i.1 ∈ (activePlanes a b x.1).erase j := Finset.mem_erase.mpr ⟨hNe,i.2⟩
  rw [← hj,hi] at hm
  exact (Finset.mem_erase.mp hm).1 rfl

/-- Each vertex of a simple bounded cell has one neighbor for every
active plane. -/
theorem card_neighbors_eq_dimension {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hP : bounded605 (region605 a b s))
    (x : RegionVertex (region605 a b s)) :
    let _ := regionVerticesFintype hSimple s
    let _ := Classical.decPred (fun y => (regionGraph hSimple s).Adj x y)
    (Finset.univ.filter (fun y => (regionGraph hSimple s).Adj x y)).card = d := by
  classical
  let V := RegionVertex (region605 a b s)
  let _ : Fintype V := regionVerticesFintype hSimple s
  let T := activePlanes a b x.1
  let neighbors := Finset.univ.filter (fun y => (regionGraph hSimple s).Adj x y)
  have hEq : neighbors = (Finset.univ : Finset T).image (neighborForActive hSimple hP x) := by
    ext y
    simp only [neighbors,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro he
      obtain ⟨i,hi,hI⟩ := inter_active_eq_erase_for_neighbor hSimple he
      exact ⟨⟨i,hi⟩,(eq_neighborForActive_of_inter hSimple hP x y ⟨i,hi⟩ hI).symm⟩
    · rintro ⟨i,rfl⟩
      exact neighborForActive_adj hSimple hP x i
  change neighbors.card = d
  rw [hEq,Finset.card_image_of_injective _ (neighborForActive_injective hSimple hP x),
    Finset.card_univ,Fintype.card_coe]
  exact ((vertex_iff_card_activePlanes hSimple s x.1).mp x.2).2

end ArrangementIncidence
