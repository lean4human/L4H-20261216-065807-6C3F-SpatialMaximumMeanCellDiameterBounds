import ArrangementVertexDirections
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace ArrangementIncidence

abbrev prefixFinEntries {n : ℕ} {α : Type*} (f : Fin (n + 1) → α) : Fin n → α :=
  fun i => f i.castSucc

@[simp] theorem prefixFinEntries_snoc {n : ℕ} {α : Type*} (f : Fin n → α) (a : α) :
    prefixFinEntries (Fin.snoc f a) = f := by
  funext i
  change (Fin.snoc f a : Fin (n + 1) → α) i.castSucc = f i
  simp

theorem snoc_prefixFinEntries {n : ℕ} {α : Type*} (f : Fin (n + 1) → α) :
    Fin.snoc (prefixFinEntries f) (f (Fin.last n)) = f :=
  Fin.snoc_init_self f

open scoped Classical

private noncomputable def cutSides {d : ℕ} (C : Set (E605 d))
    (F : E605 d →ₗ[ℝ] ℝ) (level : ℝ) : Finset Bool := by
  classical
  exact Finset.univ.filter fun sign => ∃ x ∈ C, if sign then F x < level else level < F x

/-- Cutting an open convex set by an affine hyperplane adds one feasible
side precisely when the hyperplane meets the set. -/
theorem card_cutSides {d : ℕ} {C : Set (E605 d)} (hOpen : IsOpen C) (hConvex : Convex ℝ C)
    {F : E605 d →ₗ[ℝ] ℝ} (hF : F ≠ 0) (level : ℝ) :
    (cutSides C F level).card =
      (if C.Nonempty then 1 else 0) + (if ∃ x ∈ C, F x = level then 1 else 0) := by
  classical
  let below := ∃ x ∈ C, F x < level
  let above := ∃ x ∈ C, level < F x
  let meets := ∃ x ∈ C, F x = level
  have hSurj : Function.Surjective F := LinearMap.surjective_iff_ne_zero.mpr hF
  have hBoth : below ∧ above ↔ meets := by
    constructor
    · rintro ⟨⟨x, hx, hX⟩, ⟨y, hy, hY⟩⟩
      have hOrder := (hConvex.linear_image F).ordConnected
      exact hOrder.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨hX.le, hY.le⟩
    · rintro ⟨x, hx, he⟩
      have hImg := F.isOpenMap_of_finiteDimensional hSurj C hOpen
      have hMem : level ∈ F '' C := ⟨x, hx, he⟩
      obtain ⟨l, u, ⟨hl, hu⟩, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hImg.mem_nhds hMem)
      have hL : (l + level) / 2 ∈ Set.Ioo l u := ⟨by linarith, by linarith⟩
      have hU : (u + level) / 2 ∈ Set.Ioo l u := ⟨by linarith, by linarith⟩
      obtain ⟨p, hp, hP⟩ := hI hL
      obtain ⟨q, hq, hQ⟩ := hI hU
      exact ⟨⟨p, hp, by linarith⟩, ⟨q, hq, by linarith⟩⟩
  have hNonempty : C.Nonempty ↔ below ∨ above := by
    constructor
    · rintro ⟨x, hx⟩
      rcases lt_trichotomy (F x) level with h | h | h
      · exact Or.inl ⟨x, hx, h⟩
      · exact Or.inl (hBoth.mpr ⟨x, hx, h⟩).1
      · exact Or.inr ⟨x, hx, h⟩
    · rintro (⟨x, hx, _⟩ | ⟨x, hx, _⟩) <;> exact ⟨x, hx⟩
  change (cutSides C F level).card = (if C.Nonempty then 1 else 0) + (if meets then 1 else 0)
  rw [hNonempty, ← hBoth]
  unfold cutSides
  rw [Fintype.univ_bool]
  change (({true, false} : Finset Bool).filter
    fun sign => ∃ x ∈ C, if sign then F x < level else level < F x).card = _
  rw [Finset.filter_insert, Finset.filter_singleton]
  simp only [Bool.false_eq_true, ite_true, ite_false]
  change
    Finset.card (α := Bool) (if below then insert true (if above then {false} else ∅)
      else if above then {false} else ∅) = _
  by_cases hL : below <;> by_cases hU : above <;> simp [hL, hU]

/-- The open part of an ambient set described by one strict sign vector. -/
def strictSignRegion {d n : ℕ} (C : Set (E605 d)) (a : Forms605 d n) (b : Fin n → ℝ)
    (s : Fin n → Bool) : Set (E605 d) :=
  {x ∈ C | ∀ i, inwardOffset b s i < inwardForm a s i x}

private theorem strictSignRegion_eq_inter {d n : ℕ} (C : Set (E605 d)) (a : Forms605 d n)
    (b : Fin n → ℝ) (s : Fin n → Bool) :
    strictSignRegion C a b s = C ∩ ⋂ i, {x | inwardOffset b s i < inwardForm a s i x} := by
  ext x
  simp [strictSignRegion]

/-- All sign vectors realized by strict points in the ambient set. -/
noncomputable def strictSignPatterns {d n : ℕ} (C : Set (E605 d))
    (a : Forms605 d n) (b : Fin n → ℝ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun s => (strictSignRegion C a b s).Nonempty

private theorem realizes_snoc_iff {d n : ℕ} (C : Set (E605 d)) (a : Forms605 d n)
    (b : Fin n → ℝ) (F : E605 d →ₗ[ℝ] ℝ) (level : ℝ) (s : Fin n → Bool) (side : Bool) :
    (strictSignRegion C (Fin.snoc a F) (Fin.snoc b level) (Fin.snoc s side)).Nonempty ↔
    ∃ x ∈ strictSignRegion C a b s, if side then F x < level else level < F x := by
  have hOld (x : E605 d) (i : Fin n) :
      inwardOffset (Fin.snoc b level) (Fin.snoc s side) i.castSucc <
        inwardForm (Fin.snoc a F) (Fin.snoc s side) i.castSucc x ↔
      inwardOffset b s i < inwardForm a s i x := by
    simp [inwardOffset, inwardForm]
  have hNew (x : E605 d) :
      inwardOffset (Fin.snoc b level) (Fin.snoc s side) (Fin.last n) <
        inwardForm (Fin.snoc a F) (Fin.snoc s side) (Fin.last n) x ↔
      (if side then F x < level else level < F x) := by
    cases side <;> simp [inwardOffset, inwardForm]
  constructor
  · rintro ⟨x, hx, hall⟩
    exact ⟨x, ⟨hx, fun i => (hOld x i).mp (hall i.castSucc)⟩, (hNew x).mp (hall (Fin.last n))⟩
  · rintro ⟨x, ⟨hx, hOldX⟩, hSide⟩
    refine ⟨x, hx, fun i => ?_⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact (hOld x j).mpr (hOldX j)
    · exact (hNew x).mpr hSide

/-- Inserting a hyperplane increases the number of strict sign vectors
by the number of old sign vectors realized on the hyperplane. -/
theorem card_strictSignPatterns_snoc {d n : ℕ} {C : Set (E605 d)}
    (hOpen : IsOpen C) (hConvex : Convex ℝ C)
    (a : Forms605 d n) (b : Fin n → ℝ) {F : E605 d →ₗ[ℝ] ℝ} (hF : F ≠ 0) (level : ℝ) :
    (strictSignPatterns C (Fin.snoc a F) (Fin.snoc b level)).card =
      (strictSignPatterns C a b).card +
        (strictSignPatterns (C ∩ {x | F x = level}) a b).card := by
  classical
  let S := strictSignPatterns C (Fin.snoc a F) (Fin.snoc b level)
  let R (s : Fin n → Bool) := strictSignRegion C a b s
  let restrict (u : Fin (n + 1) → Bool) := prefixFinEntries u
  have hOpenR (s : Fin n → Bool) : IsOpen (R s) := by
    change IsOpen (strictSignRegion C a b s)
    rw [strictSignRegion_eq_inter]
    exact hOpen.inter (isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (inwardForm a s i).continuous_of_finiteDimensional)
  have hConvexR (s : Fin n → Bool) : Convex ℝ (R s) := by
    change Convex ℝ (strictSignRegion C a b s)
    rw [strictSignRegion_eq_inter]
    exact hConvex.inter (convex_iInter fun i =>
      convex_halfSpace_gt (inwardForm a s i).isLinear (inwardOffset b s i))
  have hExtension (s : Fin n → Bool) (side : Bool) :
      Fin.snoc s side ∈ S ↔ side ∈ cutSides (R s) F level := by
    simpa only [S, R, strictSignPatterns, cutSides, Finset.mem_filter, Finset.mem_univ, true_and]
      using realizes_snoc_iff C a b F level s side
  have hFiber (s : Fin n → Bool) :
      (S.filter fun u => restrict u = s).card = (cutSides (R s) F level).card := by
    refine Finset.card_bij' (fun u _ => u (Fin.last n)) (fun side _ => Fin.snoc s side)
      (fun u hu => ?_) (fun side hs => ?_) (fun u hu => ?_) (fun side _ => by simp)
    · obtain ⟨hU, hR⟩ := Finset.mem_filter.mp hu
      change prefixFinEntries u = s at hR
      exact (hExtension s _).mp (by simpa only [← hR, snoc_prefixFinEntries] using hU)
    · exact Finset.mem_filter.mpr ⟨(hExtension s side).mpr hs, prefixFinEntries_snoc _ _⟩
    · have hR := (Finset.mem_filter.mp hu).2
      change prefixFinEntries u = s at hR
      rw [← hR, snoc_prefixFinEntries]
  have hSlice (s : Fin n → Bool) :
      (∃ x ∈ R s, F x = level) ↔
        (strictSignRegion (C ∩ {x | F x = level}) a b s).Nonempty := by
    constructor
    · rintro ⟨x, ⟨hx, hS⟩, hF'⟩
      exact ⟨x, ⟨hx, hF'⟩, hS⟩
    · rintro ⟨x, ⟨hx, hF'⟩, hS⟩
      exact ⟨x, ⟨hx, hS⟩, hF'⟩
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise
    (t := (Finset.univ : Finset (Fin n → Bool))) (f := restrict) (by simp)]
  simp_rw [hFiber, card_cutSides (hOpenR _) (hConvexR _) hF, hSlice]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_boole, Nat.cast_id, strictSignPatterns, R]

/-- A nonzero affine hyperplane is a translate of a copy of the next
lower-dimensional coordinate space. -/
theorem exists_slice_coordinates {d : ℕ} {F : E605 (d + 1) →ₗ[ℝ] ℝ}
    (hF : F ≠ 0) (level : ℝ) :
    ∃ p : E605 (d + 1), F p = level ∧ Nonempty (E605 d ≃ₗ[ℝ] F.ker) := by
  have hSurj : Function.Surjective F := LinearMap.surjective_iff_ne_zero.mpr hF
  obtain ⟨p, hp⟩ := hSurj level
  have hRank := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hSurj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hRank
  have hK : Module.finrank ℝ (E605 d) = Module.finrank ℝ F.ker := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  exact ⟨p, hp, ⟨LinearEquiv.ofFinrankEq (E605 d) F.ker hK⟩⟩

/-- Transfer strict sign patterns from an affine section to its
coordinate space. -/
theorem strictSignPatterns_slice_pullback {d n : ℕ} (C : Set (E605 (d + 1)))
    (a : Forms605 (d + 1) n) (b : Fin n → ℝ) {F : E605 (d + 1) →ₗ[ℝ] ℝ}
    {level : ℝ} {p : E605 (d + 1)} (hp : F p = level) (e : E605 d ≃ₗ[ℝ] F.ker) :
    strictSignPatterns (C ∩ {x | F x = level}) a b =
      strictSignPatterns {z | p + (e z : E605 (d + 1)) ∈ C}
        (fun i => (a i).comp (F.ker.subtype.comp e.toLinearMap))
        (fun i => b i - a i p) := by
  classical
  let f (i : Fin n) := (a i).comp (F.ker.subtype.comp e.toLinearMap)
  let g (i : Fin n) := b i - a i p
  have hSign (s : Fin n → Bool) (z : E605 d) (i : Fin n) :
      inwardOffset b s i < inwardForm a s i (p + (e z : E605 (d + 1))) ↔
        inwardOffset g s i < inwardForm f s i z := by
    cases hs : s i
    · simp only [inwardForm, inwardOffset, hs, Bool.false_eq_true, ite_false]
      change b i < a i (p + (e z : E605 (d + 1))) ↔ b i - a i p < a i (e z)
      rw [map_add]
      constructor <;> intro h <;> linarith
    · simp only [inwardForm, inwardOffset, hs, ite_true, LinearMap.neg_apply]
      change -b i < -a i (p + (e z : E605 (d + 1))) ↔ -(b i - a i p) < -a i (e z)
      rw [map_add]
      constructor <;> intro h <;> linarith
  ext s
  simp only [strictSignPatterns, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨hC, hx⟩, hs⟩
    let w : F.ker := ⟨x - p, LinearMap.mem_ker.mpr (by rw [map_sub, hx, hp, sub_self])⟩
    let z := e.symm w
    have hX : p + (e z : E605 (d + 1)) = x := by
      dsimp only [z]
      rw [e.apply_symm_apply]
      change p + (x - p) = x
      abel
    refine ⟨z, ?_, fun i => (hSign s z i).mp ?_⟩
    · change p + (e z : E605 (d + 1)) ∈ C
      rwa [hX]
    · rw [hX]
      exact hs i
  · rintro ⟨z, hz, hs⟩
    refine ⟨p + (e z : E605 (d + 1)), ⟨hz, ?_⟩, fun i => (hSign s z i).mpr (hs i)⟩
    have hZero := LinearMap.mem_ker.mp (e z).property
    change F (p + (e z : E605 (d + 1))) = level
    rw [map_add, hp, hZero, add_zero]

/-- The entire affine slice carries the same sign vectors after
parametrizing it by an unconstrained lower-dimensional space. -/
theorem strictSignPatterns_eq_lowerDimensional_slice {d n : ℕ} (a : Forms605 (d + 1) n)
    (b : Fin n → ℝ) {F : E605 (d + 1) →ₗ[ℝ] ℝ} (hF : F ≠ 0) (level : ℝ) :
    ∃ p : E605 (d + 1), F p = level ∧
      ∃ e : E605 d ≃ₗ[ℝ] F.ker,
        strictSignPatterns {x | F x = level} a b =
          strictSignPatterns Set.univ
            (fun i => (a i).comp (F.ker.subtype.comp e.toLinearMap))
            (fun i => b i - a i p) := by
  obtain ⟨p, hp, ⟨e⟩⟩ := exists_slice_coordinates hF level
  exact ⟨p, hp, e, by simpa using strictSignPatterns_slice_pullback Set.univ a b hp e⟩

end ArrangementIncidence
