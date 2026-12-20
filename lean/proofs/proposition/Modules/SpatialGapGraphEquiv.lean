import SpatialGapNormalization

namespace SpatialMomentNormals

noncomputable def endpointPoint (a b c : ℕ) (v : GapEndpoints) : Coefficients :=
  let q := actualEndpoints a b c v
  triplePoint q.1 q.2.1 q.2.2

private theorem endpoint_eq_or_succ (a : ℕ) (v : Bool) : a+v.toNat = a ∨ a+v.toNat = a+1 := by
  cases v <;> simp

private theorem endpoint_bounds {a m : ℕ} (ha : 1 ≤ a) (hm : a < m) (v : Bool) :
    1 ≤ a+v.toNat ∧ a+v.toNat ≤ m := by
  rcases endpoint_eq_or_succ a v with h | h <;> omega

private theorem endpoint_choice_exists (a k : ℕ) (hk : k = a ∨ k = a+1) :
    ∃ v : Bool, k = a+v.toNat := by
  rcases hk with rfl | rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

theorem endpointPoint_vertex {m a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (hc : c < m) {s : Fin (m+1) → Bool} (hCut : s (Fin.last m) = true)
    (hS : ∀ i : Fin m, s i.castSucc = decide
      (sampleIndex i ≤ a ∨ b < sampleIndex i ∧ sampleIndex i ≤ c))
    (v : GapEndpoints)
    (hv : representativeVertex (decide (a+1=b)) (decide (b+1=c)) v = true) :
    vertex605 (region605 (arrangementForms m) (arrangementOffsets m) s) (endpointPoint a b c v) := by
  have hlt := (representativeVertex_iff_actual_order hab hbc v).mp hv
  exact three_gap_endpoint_vertex ha hab hbc hc hCut hS (endpoint_eq_or_succ a v.1)
    (endpoint_eq_or_succ b v.2.1) (endpoint_eq_or_succ c v.2.2) hlt.1 hlt.2

theorem exists_endpointPoint_of_vertex {m a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (hc : c < m) {s : Fin (m+1) → Bool}
    (hS : ∀ i : Fin m, s i.castSucc = decide
      (sampleIndex i ≤ a ∨ b < sampleIndex i ∧ sampleIndex i ≤ c))
    (hCell : s ∈ cells605 (arrangementForms m) (arrangementOffsets m))
    {p : Coefficients} (hp : vertex605 (region605 (arrangementForms m) (arrangementOffsets m) s) p) :
    ∃ v : GapEndpoints, representativeVertex (decide (a+1=b)) (decide (b+1=c)) v = true ∧
      endpointPoint a b c v = p := by
  obtain ⟨A,B,C,hA,hB,hC,hAB,hBC,he⟩ := three_gap_vertex_endpoints ha hab hbc hc hS hCell hp
  obtain ⟨v,hv⟩ := endpoint_choice_exists a A hA
  obtain ⟨w,hw⟩ := endpoint_choice_exists b B hB
  obtain ⟨t,ht⟩ := endpoint_choice_exists c C hC
  refine ⟨(v,w,t),(representativeVertex_iff_actual_order hab hbc _).mpr ?_,?_⟩
  · change a+v.toNat < b+w.toNat ∧ b+w.toNat < c+t.toNat
    rw [← hv,← hw,← ht]
    exact ⟨hAB,hBC⟩
  · change triplePoint (↑(a+v.toNat)) (↑(b+w.toNat)) (↑(c+t.toNat)) = p
    rw [← hv,← hw,← ht,← he]

private theorem ordered_roots_unique {A B C D E F : ℕ}
    (hab : A < B) (hbc : B < C) (hde : D < E) (hef : E < F)
    (hEq : triplePoint A B C = triplePoint D E F) :
    A = D ∧ B = E ∧ C = F := by
  have hRoot (k : ℕ) : (k = A ∨ k = B ∨ k = C) ↔ (k = D ∨ k = E ∨ k = F) := by
    rw [← sample_root_iff,← sample_root_iff,hEq]
  have hA := (hRoot A).mp (Or.inl rfl)
  have hB := (hRoot B).mp (Or.inr (Or.inl rfl))
  have hC := (hRoot C).mp (Or.inr (Or.inr rfl))
  have hD := (hRoot D).mpr (Or.inl rfl)
  have hE := (hRoot E).mpr (Or.inr (Or.inl rfl))
  have hF := (hRoot F).mpr (Or.inr (Or.inr rfl))
  omega

theorem endpointPoint_inj {a b c : ℕ} (hab : a < b) (hbc : b < c) {u v : GapEndpoints}
    (hu : representativeVertex (decide (a+1=b)) (decide (b+1=c)) u = true)
    (hv : representativeVertex (decide (a+1=b)) (decide (b+1=c)) v = true)
    (hp : endpointPoint a b c u = endpointPoint a b c v) : u = v := by
  have hU := (representativeVertex_iff_actual_order hab hbc u).mp hu
  have hV := (representativeVertex_iff_actual_order hab hbc v).mp hv
  have ⟨h₀,h₁,h₂⟩ := ordered_roots_unique hU.1 hU.2 hV.1 hV.2 hp
  have eqBit (n : ℕ) (x y : Bool) (he : n+x.toNat = n+y.toNat) : x = y := by
    cases x <;> cases y <;> simp_all
  exact Prod.ext (eqBit a u.1 v.1 h₀)
    (Prod.ext (eqBit b u.2.1 v.2.1 h₁) (eqBit c u.2.2 v.2.2 h₂))

theorem endpointPoint_edge_iff {m a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (hc : c < m) {s : Fin (m+1) → Bool} (hCut : s (Fin.last m) = true)
    (hS : ∀ i : Fin m, s i.castSucc = decide
      (sampleIndex i ≤ a ∨ b < sampleIndex i ∧ sampleIndex i ≤ c))
    {u v : GapEndpoints}
    (hu : representativeVertex (decide (a+1=b)) (decide (b+1=c)) u = true)
    (hv : representativeVertex (decide (a+1=b)) (decide (b+1=c)) v = true) :
    edge605 (region605 (arrangementForms m) (arrangementOffsets m) s)
      (endpointPoint a b c u) (endpointPoint a b c v) ↔
      representativeAdjacent (decide (a+1=b)) (decide (b+1=c)) u v = true := by
  have hX := endpointPoint_vertex ha hab hbc hc hCut hS u hu
  have hY := endpointPoint_vertex ha hab hbc hc hCut hS v hv
  have hEdge := triplePoint_edge_iff (endpoint_bounds ha (by omega) u.1)
    (endpoint_bounds (by omega) (by omega) u.2.1)
    (endpoint_bounds (by omega) hc u.2.2)
    (endpoint_bounds ha (by omega) v.1)
    (endpoint_bounds (by omega) (by omega) v.2.1)
    (endpoint_bounds (by omega) hc v.2.2) hX hY
  exact hEdge.trans (representativeAdjacent_iff_actual_intersection hab hbc u v).symm

end SpatialMomentNormals
