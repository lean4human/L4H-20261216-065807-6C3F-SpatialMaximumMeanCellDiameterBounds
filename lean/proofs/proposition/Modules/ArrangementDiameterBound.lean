import ArrangementVertexCount

namespace ArrangementIncidence

def vertexWalk {d : ℕ} (P : Set (E605 d)) (x y : E605 d) (length : ℕ) : Prop :=
  ∃ w : ℕ → E605 d, w 0 = x ∧ w length = y ∧
    (∀ j ≤ length, vertex605 P (w j)) ∧ ∀ j < length, edge605 P (w j) (w (j+1))

private theorem shortest_vertexWalk_bound {d : ℕ} {P : Set (E605 d)} {x y : E605 d}
    [Fintype {p : E605 d // vertex605 P p}] (hWalk : ∃ length, vertexWalk P x y length) :
    ∃ length < Fintype.card {p : E605 d // vertex605 P p}, vertexWalk P x y length := by
  classical
  let r := Nat.find hWalk
  obtain ⟨w,hFirst,hLast,hVertex,hEdge⟩ : vertexWalk P x y r := Nat.find_spec hWalk
  let index (i : Fin (r+1)) : {p : E605 d // vertex605 P p} :=
    ⟨w i,hVertex i (by omega)⟩
  have hNoRepeat (i j : Fin (r+1)) (hij : i < j) (hEq : w i = w j) : False := by
    have hijVal : i.val < j.val := hij
    let delta := j.val-i.val
    let length := r-delta
    let splice (k : ℕ) := if k < i.val then w k else w (k+delta)
    have hBounds : i.val ≤ length ∧ length+delta = r ∧ length < r := by
      have hj := j.isLt
      dsimp [length,delta]
      omega
    have hSplice : vertexWalk P x y length := by
      refine ⟨splice,?_,?_,?_,?_⟩
      · by_cases hZero : 0 < i.val
        · simpa [splice,hZero] using hFirst
        · have hi : i.val = 0 := by omega
          have hj : delta = j.val := by dsimp [delta]; omega
          simp only [splice,hZero,ite_false,zero_add,hj]
          rw [← hEq]
          simpa [hi] using hFirst
      · have hN : ¬ length < i.val := by omega
        simpa [splice,hN,hBounds.2.1] using hLast
      · intro k hk
        by_cases hk' : k < i.val
        · simpa [splice,hk'] using hVertex k (by omega)
        · simpa [splice,hk'] using hVertex (k+delta) (by omega)
      · intro k hk
        by_cases hEarly : k+1 < i.val
        · have hK : k < i.val := by omega
          simpa [splice,hEarly,hK] using hEdge k (by omega)
        · by_cases hLate : i.val ≤ k
          · have hK : ¬ k < i.val := by omega
            have hStep : k+1+delta = k+delta+1 := by omega
            simpa [splice,hEarly,hK,hStep] using hEdge (k+delta) (by omega)
          · have hK : k < i.val := by omega
            have hi : k+1 = i.val := by omega
            have hj : k+1+delta = j.val := by dsimp [delta]; omega
            simp only [splice,hK,hEarly,ite_true,ite_false,hj]
            rw [← hEq,← hi]
            exact hEdge k (by omega)
    exact (Nat.not_lt_of_ge (Nat.find_min' hWalk hSplice)) hBounds.2.2
  have hInjective : Function.Injective index := by
    intro i j h
    have hEq : w i = w j := congrArg Subtype.val h
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hNoRepeat i j hlt hEq).elim
    · rfl
    · exact (hNoRepeat j i hgt hEq.symm).elim
  have hCard := Fintype.card_le_of_injective index hInjective
  rw [Fintype.card_fin] at hCard
  exact ⟨r,by omega,⟨w,hFirst,hLast,hVertex,hEdge⟩⟩

/-- The vertex count gives a uniform diameter bound for all closed
regions of the arrangement, including the empty case in the definition. -/
theorem diam_le_choose_sub_one {d n : ℕ} {a : Forms605 d n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (s : Fin n → Bool) :
    diam605 (region605 a b s) ≤ n.choose d - 1 := by
  classical
  let P := region605 a b s
  let _ := regionVerticesFintype hSimple s
  have hCard := card_regionVertices_le_choose hSimple s
  let good := {k : ℕ | ∀ x y, vertex605 P x → vertex605 P y →
    ∃ r : ℕ, r ≤ k ∧ vertexWalk P x y r}
  change sInf good ≤ n.choose d-1
  by_cases hGood : good.Nonempty
  · apply Nat.sInf_le
    obtain ⟨k,hk⟩ := hGood
    intro x y hx hy
    obtain ⟨r,_,hr⟩ := hk x y hx hy
    obtain ⟨l,hLen,hl⟩ := shortest_vertexWalk_bound ⟨r,hr⟩
    change l < Fintype.card {p : E605 d // vertex605 (region605 a b s) p} at hLen
    exact ⟨l,by omega,hl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hGood]
    simp

end ArrangementIncidence
