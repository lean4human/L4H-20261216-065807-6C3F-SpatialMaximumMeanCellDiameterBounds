import ArrangementPlanarExteriorCount
import ArrangementInducedPlane

namespace ArrangementIncidence

open SweepDirections

private theorem escaping_crossings_lift_on_plane {n : ℕ}
    {a : Forms605 3 (n + 1)} {b : Fin (n + 1) → ℝ} (hSimple : simple605 a b)
    (hn : 5 ≤ n + 1) (i : Fin (n + 1)) :
    2 * (n - 1) ≤
      ((arrangementVertices hSimple).filter fun x => i ∈ escapingActivePlanes a b x).card := by
  classical
  let perm := Equiv.swap (Fin.last n) i
  obtain ⟨p, hp, e, hPlanar⟩ := exists_simple_on_plane hSimple (by omega) i
  let f : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb.trans perm.toEmbedding
  let L : Forms605 2 n := fun j => (a (f j)).comp ((a i).ker.subtype.comp e.toLinearMap)
  let B : Fin n → ℝ := fun j => b (f j) - a (f j) p
  change simple605 L B at hPlanar
  let W := escapingPlanarCrossings hPlanar
  let V := (arrangementVertices hSimple).filter fun x => i ∈ escapingActivePlanes a b x
  let point (T : CrossingIndex n) : E605 3 := p + (e (crossingPoint hPlanar T) : E605 3)
  have hLast : perm (Fin.last n) = i := Equiv.swap_apply_left _ _
  have hNot (j : Fin n) : f j ≠ i := by
    intro he
    have h : perm j.castSucc = perm (Fin.last n) := he.trans hLast.symm
    exact Fin.castSucc_ne_last j (perm.injective h)
  have hAct (T : CrossingIndex n) : activePlanes a b (point T) = insert i (T.1.map f) := by
    have hI : i ∉ T.1.map f := by
      rintro h
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
      exact hNot j hj
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro k hk
      apply (mem_activePlanes a b _ k).mpr
      rcases Finset.mem_insert.mp hk with he | hk
      · subst k
        change a i (p + (e (crossingPoint hPlanar T) : E605 3)) = b i
        rw [map_add, hp, LinearMap.mem_ker.mp (e _).property, add_zero]
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
        have hz := crossingPoint_on_lines hPlanar T j hj
        change a (f j) (e (crossingPoint hPlanar T) : E605 3) = b (f j) - a (f j) p at hz
        change a (f j) (p + (e (crossingPoint hPlanar T) : E605 3)) = b (f j)
        rw [map_add, hz, add_sub_cancel]
    · rw [Finset.card_insert_of_notMem hI, Finset.card_map, T.2]
      exact card_activePlanes_le hSimple _
  have hVertex (T : CrossingIndex n) : point T ∈ arrangementVertices hSimple := by
    apply (mem_arrangementVertices_iff hSimple _).mpr
    rw [hAct, Finset.card_insert_of_notMem ?_, Finset.card_map, T.2]
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    exact hNot j hj
  have hEscape (T : W) : i ∈ escapingActivePlanes a b (point T.1) := by
    apply Finset.mem_filter.mpr
    refine ⟨by rw [hAct]; exact Finset.mem_insert_self _ _, ?_⟩
    obtain ⟨v, hv⟩ := (mem_escapingPlanarCrossings hPlanar T.1).mp T.property
    refine ⟨(e v : E605 3), ?_, LinearMap.mem_ker.mp (e v).property⟩
    intro k hk
    let j := perm.symm k
    have hj : perm j = k := perm.apply_symm_apply k
    rcases Fin.eq_castSucc_or_eq_last j with ⟨l, he⟩ | he
    · have hK : f l = k := by
        change perm l.castSucc = k
        rwa [← he]
      rw [← hK] at hk ⊢
      have hOff : l ∉ T.1.1 := by
        intro hm
        apply hk
        rw [hAct]
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨l, hm, rfl⟩)
      have hNotActive : l ∉ activePlanes L B (crossingPoint hPlanar T.1) := by
        rwa [activePlanes_crossingPoint hPlanar T.1]
      have h := hv l hNotActive
      change 0 < (a (f l) (e (crossingPoint hPlanar T.1) : E605 3) -
        (b (f l) - a (f l) p)) * a (f l) (e v : E605 3) at h
      change 0 < (a (f l) (p + (e (crossingPoint hPlanar T.1) : E605 3)) -
        b (f l)) * a (f l) (e v : E605 3)
      rw [map_add]
      exact (show a (f l) p + a (f l) (e (crossingPoint hPlanar T.1) : E605 3) -
        b (f l) = a (f l) (e (crossingPoint hPlanar T.1) : E605 3) -
          (b (f l) - a (f l) p) by ring) ▸ h
    · rw [he, hLast] at hj
      exfalso
      apply hk
      rw [← hj, hAct]
      exact Finset.mem_insert_self _ _
  let embed (T : W) : V := ⟨point T.1, Finset.mem_filter.mpr ⟨hVertex T.1, hEscape T⟩⟩
  have hInj : Function.Injective embed := by
    intro X Y h
    have he : point X.1 = point Y.1 := congrArg Subtype.val h
    have hEq : (e (crossingPoint hPlanar X.1) : E605 3) =
        (e (crossingPoint hPlanar Y.1) : E605 3) :=
      add_left_cancel he
    exact Subtype.ext (crossingPoint_injective_from_active hPlanar
      (e.injective (Subtype.ext hEq)))
  have hCard := Fintype.card_le_of_injective embed hInj
  rw [Fintype.card_coe, Fintype.card_coe] at hCard
  exact (card_escapingPlanarCrossings_ge hPlanar (by omega)).trans hCard

/-- Each supporting plane contributes at least (2(n-2)) incidences
with vertices that have a strict escape direction tangent to that plane. -/
theorem sum_card_escapingActivePlanes_ge {n : ℕ} {a : Forms605 3 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (hn : 5 ≤ n) :
    2 * n * (n - 2) ≤ ∑ p ∈ arrangementVertices hSimple, (escapingActivePlanes a b p).card := by
  classical
  cases n with
  | zero => omega
  | succ n =>
    let V := arrangementVertices hSimple
    let I : Finset (Fin (n + 1)) := Finset.univ
    let r (p : E605 3) (i : Fin (n + 1)) := i ∈ escapingActivePlanes a b p
    have hA (p : E605 3) : I.bipartiteAbove r p = escapingActivePlanes a b p := by
      ext i
      simp [I, r]
    have hSum := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r (s := V) (t := I)
    simp_rw [hA] at hSum
    change _ ≤ ∑ p ∈ V, (escapingActivePlanes a b p).card
    rw [hSum]
    have hBound (i : Fin (n + 1)) (hi : i ∈ I) :
        2 * ((n + 1) - 2) ≤ (V.bipartiteBelow r i).card := by
      -- The induced arrangement on this plane has n lines.
      exact (by omega : 2 * ((n + 1) - 2) ≤ 2 * (n - 1)).trans
        (escaping_crossings_lift_on_plane hSimple hn i)
    have hCard := Finset.sum_le_sum (s := I) hBound
    simpa [I, Finset.sum_const, Nat.nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hCard

end ArrangementIncidence
