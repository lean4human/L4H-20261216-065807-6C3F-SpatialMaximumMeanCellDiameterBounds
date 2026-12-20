import ArrangementOffsetForms
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Dual.Basis

namespace ArrangementIncidence

private noncomputable def offsetCoefficients (n : ℕ) :
    ((Fin n → ℝ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  (Pi.basisFun ℝ (Fin n)).toDualEquiv.symm

/-- A tuple is extreme if its normalized form is an extreme point of
the convex hull of the normalized forms of all tuples. -/
def extremeConcurrenceTuple {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : ConcurrenceTuple d n) : Prop :=
  offsetCoefficients n (concurrenceForm hSimple T) ∈
    (convexHull ℝ (Set.range (offsetCoefficients n ∘ concurrenceForm hSimple))).extremePoints ℝ

theorem extreme_tuple_not_between {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    {hSimple : simple605 a b} {T T₁ T₂ : ConcurrenceTuple d n}
    (hExtreme : extremeConcurrenceTuple hSimple T) (hne : T₁ ≠ T) :
    concurrenceForm hSimple T ∉ openSegment ℝ
      (concurrenceForm hSimple T₁) (concurrenceForm hSimple T₂) := by
  rintro ⟨u, v, hu, hv, huv, hSum⟩
  let coeff := offsetCoefficients n
  let vector := coeff ∘ concurrenceForm hSimple
  have hSeg : vector T ∈ openSegment ℝ (vector T₁) (vector T₂) := by
    refine ⟨u, v, hu, hv, huv, ?_⟩
    simpa only [vector, Function.comp_apply, map_add, map_smul] using congrArg coeff hSum
  have hEq := (mem_extremePoints.mp hExtreme).2 _
    (subset_convexHull ℝ (Set.range vector) ⟨T₁, rfl⟩)
    _ (subset_convexHull ℝ (Set.range vector) ⟨T₂, rfl⟩) hSeg
  exact hne ((coeff.injective.comp (concurrenceForm_injective hSimple)) hEq.1)

/-- There are at least n-d extreme tuples. The anchored residuals force
the span of the extreme points to have at least that dimension. -/
theorem card_extremeConcurrenceTuple_ge {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (hd : d ≤ n) :
    n - d ≤ {T : ConcurrenceTuple d n | extremeConcurrenceTuple hSimple T}.ncard := by
  classical
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := d) (by simpa using hd)
  let coeff := offsetCoefficients n
  let vector := coeff ∘ concurrenceForm hSimple
  let forms := Set.range vector
  let hull := convexHull ℝ forms
  let extreme := hull.extremePoints ℝ
  have hFinite : forms.Finite := Set.finite_range vector
  have hExtSub : extreme ⊆ forms := extremePoints_convexHull_subset
  have hFiniteExtreme : extreme.Finite := hFinite.subset hExtSub
  have hHull : convexHull ℝ extreme = hull := by
    rw [← (hFiniteExtreme.isCompact_convexHull ℝ).isClosed.closure_eq]
    exact closure_convexHull_extremePoints (hFinite.isCompact_convexHull ℝ)
      (convex_convexHull ℝ forms)
  have hSpan : forms ⊆ Submodule.span ℝ extreme := by
    intro x hx
    have hX : x ∈ convexHull ℝ extreme := hHull ▸ subset_convexHull ℝ forms hx
    exact convexHull_min Submodule.subset_span (Submodule.span ℝ extreme).convex hX
  let anchor := fun i : {i : Fin n // i ∉ S} => coeff (offsetResidual hSimple hS i)
  have hAnchor := (anchored_offsetResiduals_independent hSimple hS).map' coeff.toLinearMap
    (LinearMap.ker_eq_bot.mpr coeff.injective)
  have hRange : Set.range anchor ⊆ Submodule.span ℝ extreme := by
    rintro _ ⟨i, rfl⟩
    let T : ConcurrenceTuple d n :=
      ⟨insert i.1 S, by rw [Finset.card_insert_of_notMem i.property, hS]⟩
    let weight := offsetResidual hSimple hS i b
    have hWeight : weight ≠ 0 := offsetResidual_reference_ne_zero hSimple hS i.property
    have hScale : weight • vector T = anchor i := by
      change weight • coeff (concurrenceForm hSimple T) = _
      rw [concurrenceForm_eq_normalizedOffsetResidual hSimple T hS i i.property rfl, ← map_smul]
      change coeff (weight • (weight⁻¹ • offsetResidual hSimple hS i)) = anchor i
      rw [smul_smul, mul_inv_cancel₀ hWeight, one_smul]
    rw [← hScale]
    exact Submodule.smul_mem _ _ (hSpan ⟨T, rfl⟩)
  let _ := hFiniteExtreme.fintype
  have hRank := linearIndependent_le_span_aux' anchor hAnchor extreme hRange
  have hCompl : Fintype.card {i : Fin n // i ∉ S} = n - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS]
  have hLower : n - d ≤ extreme.ncard := by
    simpa only [hCompl, Set.ncard_eq_toFinset_card', Set.toFinset_card] using hRank
  let good := {T : ConcurrenceTuple d n | extremeConcurrenceTuple hSimple T}
  have hGood : extreme ⊆ vector '' good := by
    intro x hx
    obtain ⟨T, rfl⟩ := hExtSub hx
    exact ⟨T, hx, rfl⟩
  have hInj := coeff.injective.comp (concurrenceForm_injective hSimple)
  have hCard := Set.ncard_le_ncard hGood ((Set.toFinite good).image vector)
  rw [Set.ncard_image_of_injective good hInj] at hCard
  exact hLower.trans hCard

end ArrangementIncidence
