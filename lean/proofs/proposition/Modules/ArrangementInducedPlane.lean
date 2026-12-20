import ArrangementAffinePosition

namespace ArrangementIncidence

theorem affineGeneralPosition_perm {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hPosition : affineGeneralPosition a b) (perm : Fin n ≃ Fin n) :
    affineGeneralPosition (a ∘ perm) (b ∘ perm) := by
  classical
  constructor
  · intro T hT values
    obtain ⟨x, hx⟩ := hPosition.1 (T.map perm.toEmbedding) (by simpa using hT)
      (values ∘ perm.symm)
    refine ⟨x, fun i hi => ?_⟩
    have he := hx (perm i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    simpa only [Function.comp_apply, perm.symm_apply_apply] using he
  · intro T hT
    rintro ⟨x, hx⟩
    apply hPosition.2 (T.map perm.toEmbedding) (by simpa using hT)
    refine ⟨x, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact hx j hj

/-- The arrangement induced on any chosen plane in a simple
three-dimensional arrangement is a simple planar arrangement. -/
theorem exists_simple_on_plane {n : ℕ} {a : Forms605 3 (n + 1)} {b : Fin (n + 1) → ℝ}
    (hSimple : simple605 a b) (hn : 3 ≤ n + 1) (i : Fin (n + 1)) :
    let perm := Equiv.swap (Fin.last n) i
    ∃ p : E605 3, a i p = b i ∧
      ∃ e : E605 2 ≃ₗ[ℝ] (a i).ker,
        simple605
          (fun j : Fin n => (a (perm j.castSucc)).comp ((a i).ker.subtype.comp e.toLinearMap))
          (fun j : Fin n => b (perm j.castSucc) - a (perm j.castSucc) p) := by
  classical
  let perm := Equiv.swap (Fin.last n) i
  let a₀ : Forms605 3 n := prefixFinEntries (a ∘ perm)
  let b₀ : Fin n → ℝ := prefixFinEntries (b ∘ perm)
  have hLast : perm (Fin.last n) = i := Equiv.swap_apply_left _ _
  have ha : Fin.snoc a₀ (a i) = a ∘ perm := by
    have he := snoc_prefixFinEntries (a ∘ perm)
    simp only [Function.comp_apply, hLast] at he
    exact he
  have hb : Fin.snoc b₀ (b i) = b ∘ perm := by
    have he := snoc_prefixFinEntries (b ∘ perm)
    simp only [Function.comp_apply, hLast] at he
    exact he
  have hPosition : affineGeneralPosition (Fin.snoc a₀ (a i)) (Fin.snoc b₀ (b i)) := by
    rw [ha, hb]
    exact affineGeneralPosition_perm (affineGeneralPosition_of_simple hSimple hn) perm
  obtain ⟨p, hp, e, _⟩ :=
    strictSignPatterns_eq_lowerDimensional_slice a₀ b₀ (hSimple.1 i) (b i)
  refine ⟨p, hp, e, ?_⟩
  exact simple_of_affineGeneralPosition (by decide) (affineGeneralPosition_slice hPosition hp e)

end ArrangementIncidence
