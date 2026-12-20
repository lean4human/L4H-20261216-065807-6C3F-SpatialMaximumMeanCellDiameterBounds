import ArrangementVertexChambers
import SpatialBoundedSide
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace ArrangementIncidence

open Filter
open scoped Topology

/-- A nonzero direction satisfying all weak homogeneous signs can be
perturbed to one satisfying all the strict signs. -/
theorem exists_strict_recession_direction
    {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (hd : d ≤ n) (s : Fin n → Bool) {v : E605 d}
    (hv : v ≠ 0) (hWeak : ∀ i, 0 ≤ inwardForm a s i v) :
    ∃ u : E605 d, ∀ i, 0 < inwardForm a s i u := by
  classical
  let Z := Finset.univ.filter fun i => inwardForm a s i v = 0
  have hZ : ∀ i, i ∈ Z ↔ inwardForm a s i v = 0 := by intro i; simp [Z]
  have hSmall : Z.card < d := by
    by_contra! hLarge
    obtain ⟨T, hSub, hCard⟩ := Finset.exists_subset_card_eq hLarge
    let e := activeEvaluationEquiv hSimple s hCard
    apply hv
    apply e.injective
    funext i
    change inwardForm a s i v = inwardForm a s i 0
    rw [map_zero]
    exact (hZ i).mp (hSub i.property)
  obtain ⟨T, hSub, _, hCard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ Z) hSmall.le (by simpa using hd)
  let e := activeEvaluationEquiv hSimple s hCard
  let u := e.symm (fun _ => 1)
  have hU (i : Fin n) (hi : i ∈ Z) : inwardForm a s i u = 1 := by
    change e (e.symm _) (⟨i, hSub hi⟩ : T) = _
    rw [e.apply_symm_apply]
  have hOff : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, i ∉ Z → 0 < inwardForm a s i (v + t • u) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ Z
    · exact Eventually.of_forall (fun _ h => (h hi).elim)
    · have hPos := lt_of_le_of_ne (hWeak i) (fun he => hi ((hZ i).mpr he.symm))
      have hAt : 0 < inwardForm a s i v + (0 : ℝ) * inwardForm a s i u := by simpa using hPos
      have hCont : Continuous (fun t : ℝ => inwardForm a s i v + t * inwardForm a s i u) :=
        continuous_const.add (continuous_id.mul continuous_const)
      filter_upwards [hCont.continuousAt.eventually (lt_mem_nhds hAt)] with t ht
      intro _
      simpa only [map_add, map_smul, smul_eq_mul] using ht
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hOff
  let t := ε / 2
  have ht : 0 < t := by positivity
  have hIn : t ∈ Metric.ball (0 : ℝ) ε := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using (show t < ε by dsimp [t]; linarith)
  refine ⟨v + t • u, fun i => ?_⟩
  by_cases hi : i ∈ Z
  · rw [map_add, map_smul, smul_eq_mul, (hZ i).mp hi, hU i hi, mul_one, zero_add]
    exact ht
  · exact hBall hIn i hi

/-- An unbounded system of weak affine signs has a nonzero weak direction.
Normalize a sequence of unbounded norm and take a limit on the unit sphere. -/
theorem exists_weak_recession_of_unbounded
    {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ} (s : Fin n → Bool)
    (hUnbounded : ¬ bounded605 (region605 a b s)) :
    ∃ v : E605 d, v ≠ 0 ∧ ∀ i, 0 ≤ inwardForm a s i v := by
  classical
  have hLarge (k : ℕ) : ∃ x ∈ region605 a b s, (k : ℝ) + 1 < ‖x‖ := by
    by_contra! h
    refine hUnbounded ⟨(k : ℝ) + 1, fun x hx i => ?_⟩
    exact (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans (h x hx)
  choose x hx hNorm using hLarge
  have hPositive (k : ℕ) : 0 < ‖x k‖ := by
    exact lt_trans (by positivity : (0 : ℝ) < (k : ℝ) + 1) (hNorm k)
  let u (k : ℕ) := ‖x k‖⁻¹ • x k
  have hUnit (k : ℕ) : u k ∈ Metric.sphere (0 : E605 d) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖‖x k‖⁻¹ • x k‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hPositive k)),
      inv_mul_cancel₀ (hPositive k).ne']
  obtain ⟨v, hv, φ, hφ, hLim⟩ := (isCompact_sphere (0 : E605 d) 1).isSeqCompact hUnit
  have hvNonzero : v ≠ 0 := by
    intro he
    simp [he] at hv
  refine ⟨v, hvNonzero, fun i => ?_⟩
  have hNormLim : Tendsto (fun k => ‖x k‖) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    obtain ⟨m, hm⟩ := exists_nat_gt r
    filter_upwards [eventually_ge_atTop m] with k hk
    have hK : (m : ℝ) ≤ k := by exact_mod_cast hk
    linarith [hNorm k]
  have hScale : Tendsto (fun k => ‖x (φ k)‖⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (hNormLim.comp hφ.tendsto_atTop)
  have hLeft : Tendsto (fun k => ‖x (φ k)‖⁻¹ * inwardOffset b s i) atTop (𝓝 0) := by
    simpa only [zero_mul] using hScale.mul_const (inwardOffset b s i)
  have hRight : Tendsto (fun k => inwardForm a s i (u (φ k))) atTop
      (𝓝 (inwardForm a s i v)) :=
    (inwardForm a s i).continuous_of_finiteDimensional.continuousAt.tendsto.comp hLim
  apply le_of_tendsto_of_tendsto' hLeft hRight
  intro k
  have hSign := (mem_region_iff_inward a b s _).mp (hx (φ k)) i
  change ‖x (φ k)‖⁻¹ * inwardOffset b s i ≤
    inwardForm a s i (‖x (φ k)‖⁻¹ • x (φ k))
  rw [map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hSign (inv_nonneg.mpr (norm_nonneg _))

/-- For a nonempty region of a simple arrangement, unboundedness is
equivalent to the existence of a direction with the same strict signs. -/
theorem unbounded_iff_exists_strict_recession
    {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (hd : d ≤ n) (hn : 0 < n) {s : Fin n → Bool}
    (hNonempty : (region605 a b s).Nonempty) :
    ¬ bounded605 (region605 a b s) ↔ ∃ u : E605 d, ∀ i, 0 < inwardForm a s i u := by
  constructor
  · intro hUnbounded
    obtain ⟨u, hu, hWeak⟩ := exists_weak_recession_of_unbounded s hUnbounded
    exact exists_strict_recession_direction hSimple hd s hu hWeak
  · rintro ⟨u, hu⟩
    obtain ⟨p, hp⟩ := hNonempty
    have hNe : u ≠ 0 := by
      intro he
      simpa [he] using hu ⟨0, hn⟩
    apply SpatialMomentNormals.not_bounded_of_ray hp hNe
    intro i
    have h := (hu i).le
    cases hs : s i <;> simpa [inwardForm, hs] using h

/-- Among the incident chambers, the ones omitted by the bounded-cell
finset are exactly those counted by strict directions. -/
theorem incident_chamber_unbounded_iff_exists_strict_recession
    {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    (hd : d ≤ n) (hn : 0 < n) {p : E605 d} {s : Fin n → Bool}
    (hs : s ∈ vertexChambers a b p) :
    s ∉ cells605 a b ↔ ∃ u : E605 d, ∀ i, 0 < inwardForm a s i u := by
  have hp := (mem_vertexChambers a b p s).mp hs
  have hStrict := exists_strict_sign_point_of_vertex hSimple hp
  have hBound : s ∈ cells605 a b ↔ bounded605 (region605 a b s) := by
    classical
    simp only [cells605, Finset.mem_filter, Finset.mem_univ, true_and, hStrict]
  rw [hBound]
  exact unbounded_iff_exists_strict_recession hSimple hd hn ⟨p, hp.1⟩

end ArrangementIncidence
