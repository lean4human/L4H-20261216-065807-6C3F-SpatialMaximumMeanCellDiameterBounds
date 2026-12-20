import ArrangementSeparatingForm

namespace ArrangementIncidence

private theorem reaches_max_avoiding_level {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hBound : bounded605 (region605 a b s))
    (X : Finset (RegionVertex (region605 a b s))) (F : E605 d →ₗ[ℝ] ℝ) (level : ℝ)
    (hX : ∀ x ∈ X, F x.1 = level)
    {u y : RegionVertex (region605 a b s)} (hu : u ∉ X) (hU : level ≤ F u.1)
    (hY : level < F y.1) (hMax : ∀ p ∈ region605 a b s, F p ≤ F y.1) :
    (regionGraph hSimple s |>.induce {v | v ∉ X}).Reachable
      ⟨u,hu⟩ ⟨y,fun h => hY.ne (hX y h).symm⟩ := by
  let P := region605 a b s
  let G := regionGraph hSimple s
  let remain : Set (RegionVertex P) := {v | v ∉ X}
  have hYn : y ∉ X := fun h => hY.ne (hX y h).symm
  have from_above (v : RegionVertex P) (hv : level < F v.1) :
      (G.induce remain).Reachable
        ⟨v,fun h => hv.ne (hX v h).symm⟩ ⟨y,hYn⟩ := by
    let above : Set (RegionVertex P) := {z | F v.1 ≤ F z.1}
    have hSub : above ⊆ remain := by
      intro z hz hMem
      have hV := hX z hMem
      have hZ : F v.1 ≤ F z.1 := hz
      linarith
    have hR := reachable_max_above_level hSimple hBound F (F v.1) (x := v) le_rfl hMax
    exact hR.map (G.induceHomOfLE hSub).toHom
  rcases lt_or_eq_of_le hU with hLt | hEq
  · exact from_above u hLt
  · have hImp : F u.1 < F y.1 := by linarith
    obtain ⟨v,hV,hAdj,hBetter⟩ := exists_improving_edge hSimple hBound u.2 y.2.1 F hImp
    let v' : RegionVertex P := ⟨v,hV⟩
    have hV' : level < F v'.1 := by change level < F v; linarith
    have hNot : v' ∉ X := fun h => hV'.ne (hX v' h).symm
    have hEdge : (G.induce remain).Adj ⟨u,hu⟩ ⟨v',hNot⟩ := hAdj
    exact hEdge.reachable.trans (from_above v' hV')

/-- Deleting fewer vertices than the ambient dimension leaves the
graph of a bounded full-dimensional simple cell connected. -/
theorem path_avoiding_fewer_than_dimension {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} (hCell : s ∈ cells605 a b)
    (X : Finset (RegionVertex (region605 a b s))) (hCard : X.card < d)
    {u v : RegionVertex (region605 a b s)} (hu : u ∉ X) (hv : v ∉ X) :
    (regionGraph hSimple s |>.induce {w | w ∉ X}).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
  let P := region605 a b s
  have hData := hCell
  simp only [cells605,Finset.mem_filter,Finset.mem_univ,true_and] at hData
  have hBound := hData.2
  obtain ⟨F,hF,hX⟩ := exists_form_constant_on_finite X hCard
    (fun x : RegionVertex P => x.1) u.1
  have use_sign (L : E605 d →ₗ[ℝ] ℝ) (hL : ∀ x ∈ X, L x.1 = L u.1)
      (hV : L u.1 ≤ L v.1) {p : E605 d} (hp : p ∈ P) (hP : L u.1 < L p) :
      (regionGraph hSimple s |>.induce {w | w ∉ X}).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
    obtain ⟨y,hY,hMax⟩ := exists_vertex_maximizing hBound ⟨u.1,u.2.1⟩ L
    have hY' : L u.1 < L y := hP.trans_le (hMax p hp)
    have hU := reaches_max_avoiding_level hSimple hBound X L (L u.1) hL
      hu le_rfl (y := ⟨y,hY⟩) hY' hMax
    have hV' := reaches_max_avoiding_level hSimple hBound X L (L u.1) hL
      hv hV (y := ⟨y,hY⟩) hY' hMax
    exact hU.trans hV'.symm
  have hNeg : ∀ x ∈ X, (-F) x.1 = (-F) u.1 := by
    intro x hx
    simp [hX x hx]
  rcases lt_trichotomy (F u.1) (F v.1) with hLt | hEq | hGt
  · exact use_sign F hX hLt.le v.2.1 hLt
  · obtain ⟨p,hp,hD⟩ := exists_point_with_different_value hCell hF (F u.1)
    rcases lt_or_gt_of_ne hD with hP | hP
    · exact use_sign (-F) hNeg (by simp [hEq]) hp (by simpa using hP)
    · exact use_sign F hX hEq.le hp hP
  · exact use_sign (-F) hNeg (by simpa using hGt.le) v.2.1 (by simpa using hGt)

end ArrangementIncidence
