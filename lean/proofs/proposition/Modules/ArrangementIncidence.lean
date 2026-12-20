import Target
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

namespace ArrangementIncidence

open Filter
open scoped Topology

/-- The supporting hyperplanes containing a point. -/
noncomputable def activePlanes {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ)
    (p : E605 d) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => a i p = b i)

@[simp] theorem mem_activePlanes {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ)
    (p : E605 d) (i : Fin n) : i ∈ activePlanes a b p ↔ a i p = b i := by
  classical
  simp [activePlanes]

theorem card_activePlanes_le {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (p : E605 d) : (activePlanes a b p).card ≤ d := by
  by_contra! h
  obtain ⟨T,hT,hCard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
  exact hSimple.2.2 T hCard
    ⟨p,fun i hi => (mem_activePlanes a b p i).mp (hT hi)⟩

theorem exists_common_kernel_direction {d n : ℕ} (a : Forms605 d n)
    (T : Finset (Fin n)) (hCard : T.card < d) :
    ∃ v : E605 d, v ≠ 0 ∧ ∀ i ∈ T, a i v = 0 := by
  let f : E605 d →ₗ[ℝ] (T → ℝ) := LinearMap.pi (fun i : T => a i)
  have hNoninj : ¬ Function.Injective f := by
    intro hInj
    have hRank := f.finrank_le_finrank_of_injective hInj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe] at hRank
    omega
  unfold Function.Injective at hNoninj
  push Not at hNoninj
  obtain ⟨v,w,heq,hne⟩ := hNoninj
  refine ⟨v-w,sub_ne_zero.mpr hne,fun i hi => ?_⟩
  have hf : f (v-w) = 0 := by rw [map_sub,heq,sub_self]
  exact congrFun hf ⟨i,hi⟩

private theorem eventually_le_halfspace {d : ℕ} (f : E605 d →ₗ[ℝ] ℝ)
    (p v : E605 d) (b : ℝ) (hp : f p ≤ b) (hv : f p = b → f v = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, f (p + t • v) ≤ b := by
  by_cases hEq : f p = b
  · exact Eventually.of_forall (fun t => by simpa [map_add,map_smul,hv hEq] using hp)
  · have hStrict := lt_of_le_of_ne hp hEq
    have hCont : Continuous (fun t : ℝ => f p + t * f v) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hAt : f p + (0 : ℝ) * f v < b := by simpa using hStrict
    filter_upwards [hCont.continuousAt.eventually (gt_mem_nhds hAt)] with t ht
    simpa [map_add,map_smul,smul_eq_mul] using ht.le

theorem eventually_mem_region {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    {s : Fin n → Bool} {p : E605 d} (hp : p ∈ region605 a b s)
    (v : E605 d) (hv : ∀ i, a i p = b i → a i v = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ region605 a b s := by
  change (∀ i, if s i then a i p ≤ b i else b i ≤ a i p) at hp
  change ∀ᶠ t : ℝ in 𝓝 0, ∀ i,
    if s i then a i (p+t • v) ≤ b i else b i ≤ a i (p+t • v)
  apply eventually_all.mpr
  intro i
  cases hs : s i
  · have hLe : (-a i) p ≤ -b i := by simpa [hs] using hp i
    have hDir : (-a i) p = -b i → (-a i) v = 0 := by
      intro he
      have hEq : a i p = b i := by simpa using he
      simp [hv i hEq]
    simpa [hs] using eventually_le_halfspace (-a i) p v (-b i) hLe hDir
  · have hLe : a i p ≤ b i := by simpa [hs] using hp i
    simpa [hs] using eventually_le_halfspace (a i) p v (b i) hLe (hv i)

theorem exists_two_steps_mem_region {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    {s : Fin n → Bool} {p : E605 d} (hp : p ∈ region605 a b s)
    (v : E605 d) (hv : ∀ i, a i p = b i → a i v = 0) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ region605 a b s ∧ p + (-t) • v ∈ region605 a b s := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (eventually_mem_region hp v hv)
  let t := ε / 2
  refine ⟨t,by positivity,hBall ?_,hBall ?_⟩
  all_goals
    simp [Metric.mem_ball, abs_of_nonneg hε.le,t]
    linarith

theorem active_of_midpoint {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    {s : Fin n → Bool} {p y z : E605 d} (hy : y ∈ region605 a b s)
    (hz : z ∈ region605 a b s) (hMid : p+p = y+z) {i : Fin n}
    (hp : a i p = b i) : a i y = b i ∧ a i z = b i := by
  have hSum := congrArg (a i) hMid
  simp only [map_add,hp] at hSum
  have hy' := show if s i then a i y ≤ b i else b i ≤ a i y from hy i
  have hz' := show if s i then a i z ≤ b i else b i ≤ a i z from hz i
  cases hSign : s i <;>
    simp (config := {failIfUnchanged := false}) [hSign] at hy' hz' <;>
    constructor <;> linarith

/-- A point of a closed cell is a vertex exactly when it lies on the
full number of supporting hyperplanes allowed by simplicity. -/
theorem vertex_iff_card_activePlanes {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (s : Fin n → Bool) (p : E605 d) :
    vertex605 (region605 a b s) p ↔ p ∈ region605 a b s ∧ (activePlanes a b p).card = d := by
  constructor
  · intro hVert
    refine ⟨hVert.1,le_antisymm (card_activePlanes_le hSimple p) ?_⟩
    by_contra! h
    obtain ⟨v,hv,hZero⟩ := exists_common_kernel_direction a (activePlanes a b p) h
    obtain ⟨t,ht,hy,hz⟩ := exists_two_steps_mem_region hVert.1 v
      (fun i hi => hZero i ((mem_activePlanes a b p i).mpr hi))
    have he := hVert.2 _ hy _ hz (by module)
    apply hv
    funext j
    have hEq := congrFun he j
    change p j + t * v j = p j + (-t) * v j at hEq
    have hMul : t * v j = 0 := by linear_combination hEq / 2
    exact (mul_eq_zero.mp hMul).resolve_left ht.ne'
  · rintro ⟨hp,hCard⟩
    refine ⟨hp,fun y hy z hz hMid => ?_⟩
    obtain ⟨q,_,hUnique⟩ := hSimple.2.1 (activePlanes a b p) hCard
    exact (hUnique y (fun i hi => (active_of_midpoint hy hz hMid ((mem_activePlanes a b p i).mp hi)).1)).trans
      (hUnique z (fun i hi => (active_of_midpoint hy hz hMid ((mem_activePlanes a b p i).mp hi)).2)).symm

end ArrangementIncidence
