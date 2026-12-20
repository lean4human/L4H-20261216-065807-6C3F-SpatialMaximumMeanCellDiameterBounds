import SpatialShellAdjacency

namespace SpatialMomentNormals

abbrev ShellIndex := Bool × ℕ

def shellWalk (m : ℕ) (u v : ShellIndex) (length : ℕ) : Prop :=
  ∃ w : ℕ → ShellIndex, w 0 = u ∧ w length = v ∧
    (∀ i ≤ length, shellIndexValid m (w i)) ∧ ∀ i < length, shellNeighbors m (w i) (w (i+1))

theorem shellNeighbors_symm {m : ℕ} {u v : ShellIndex} (h : shellNeighbors m u v) :
    shellNeighbors m v u := by
  rcases u with ⟨a,i⟩
  rcases v with ⟨b,j⟩
  cases a <;> cases b <;>
    simp only [shellNeighbors,cycleNeighbors,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
    tauto

theorem shellWalk_zero {m : ℕ} {v : ShellIndex} (hv : shellIndexValid m v) :
    shellWalk m v v 0 := by
  exact ⟨fun _ => v,rfl,rfl,fun _ _ => hv,fun i hi => (Nat.not_lt_zero i hi).elim⟩

theorem shellWalk_edge {m : ℕ} {u v : ShellIndex} (hu : shellIndexValid m u)
    (hv : shellIndexValid m v) (he : shellNeighbors m u v) :
    shellWalk m u v 1 := by
  let w (i : ℕ) := if i=0 then u else v
  refine ⟨w,by simp [w],by simp [w],?_,?_⟩
  · intro i _
    by_cases hi : i=0 <;> simp [w,hi,hu,hv]
  · intro i hi
    have : i=0 := by omega
    subst i
    simpa [w] using he

theorem shellWalk_append {m : ℕ} {u v z : ShellIndex} {a b : ℕ}
    (ha : shellWalk m u v a) (hb : shellWalk m v z b) : shellWalk m u z (a+b) := by
  obtain ⟨p,hPU,hPV,hP,hPE⟩ := ha
  obtain ⟨q,hQV,hQZ,hQ,hQE⟩ := hb
  let w (i : ℕ) := if i<a then p i else q (i-a)
  refine ⟨w,?_,?_,?_,?_⟩
  · by_cases ha : 0<a
    · simpa [w,ha] using hPU
    · have h0 : a=0 := by omega
      subst a
      simpa [w] using hQV.trans (hPV.symm.trans hPU)
  · simpa [w,Nat.not_lt.mpr (Nat.le_add_right _ _)] using hQZ
  · intro i hi
    by_cases he : i<a
    · simpa [w,he] using hP i (by omega)
    · simpa [w,he] using hQ (i-a) (by omega)
  · intro i hi
    by_cases hEarly : i+1<a
    · have hBefore : i<a := by omega
      simpa [w,hBefore,hEarly] using hPE i (by omega)
    · by_cases hBefore : i<a
      · have hA : i+1=a := by omega
        simpa [w,hBefore,hEarly,hA,hQV,hPV] using hPE i (by omega)
      · have hStep : i+1-a=(i-a)+1 := by omega
        simpa [w,hBefore,hEarly,hStep] using hQE (i-a) (by omega)

theorem shellWalk_reverse {m : ℕ} {u v : ShellIndex} {a : ℕ}
    (h : shellWalk m u v a) : shellWalk m v u a := by
  obtain ⟨p,hU,hV,hP,hEdge⟩ := h
  refine ⟨fun i => p (a-i),by simpa using hV,by simpa using hU,
    fun i _ => hP _ (Nat.sub_le _ _),?_⟩
  intro i hi
  have hStep : a-(i+1)+1 = a-i := by omega
  have he := hEdge (a-(i+1)) (by omega)
  rw [hStep] at he
  exact shellNeighbors_symm he

/-- Within each layer the vertices with indices from one through the last
form a cycle. The endpoint vertices belong to both cycles. -/
def shellLayerVertex (m : ℕ) (top : Bool) (i : ℕ) : ShellIndex :=
  (if i=1 ∨ i=m then true else top,i)

theorem shellLayerVertex_valid {m i : ℕ} (hi : 1 ≤ i ∧ i ≤ m) (top : Bool) :
    shellIndexValid m (shellLayerVertex m top i) := by
  cases top <;> simp [shellLayerVertex,shellIndexValid,hi]
  all_goals omega

theorem shell_eq_layerVertex {m : ℕ} {v : ShellIndex} (hv : shellIndexValid m v) :
    v = shellLayerVertex m v.1 v.2 := by
  rcases v with ⟨top,i⟩
  cases top <;> simp [shellLayerVertex,shellIndexValid] at hv ⊢
  all_goals omega

theorem shellLayerVertex_index_bounds {m : ℕ} {v : ShellIndex} (hv : shellIndexValid m v) :
    1 ≤ v.2 ∧ v.2 ≤ m := by
  rcases v with ⟨top,i⟩
  cases top <;> simp [shellIndexValid] at hv ⊢ <;> omega

theorem shellLayerVertex_adj {m i j : ℕ} (hm : 4 ≤ m)
    (hi : 1 ≤ i ∧ i ≤ m) (hj : 1 ≤ j ∧ j ≤ m)
    (top : Bool) (he : cycleNeighbors m i j) :
    shellNeighbors m (shellLayerVertex m top i) (shellLayerVertex m top j) := by
  cases top <;> simp only [shellLayerVertex,shellNeighbors]
  · split_ifs <;> simp_all [cycleNeighbors,shellCrossNeighbors] <;> omega
  · simpa using he

def shellForward (m i j : ℕ) : ℕ := if i ≤ j then j-i else m+j-i

theorem shell_forward_walk {m i j : ℕ} (hm : 4 ≤ m)
    (hi : 1 ≤ i ∧ i ≤ m) (hj : 1 ≤ j ∧ j ≤ m) (top : Bool) :
    shellWalk m (shellLayerVertex m top i) (shellLayerVertex m top j)
      (shellForward m i j) := by
  let d := shellForward m i j
  let u (k : ℕ) := if i+k ≤ m then i+k else i+k-m
  have hD : d < m := by dsimp [d,shellForward]; split <;> omega
  have hU (k : ℕ) (hk : k ≤ d) : 1 ≤ u k ∧ u k ≤ m := by
    dsimp [u]
    split <;> omega
  have hLast : u d = j := by
    dsimp [u,d,shellForward]
    split_ifs <;> omega
  have hStep (k : ℕ) (hk : k < d) : cycleNeighbors m (u k) (u (k+1)) := by
    dsimp [u,cycleNeighbors]
    split_ifs <;> omega
  refine ⟨fun k => shellLayerVertex m top (u k),?_,?_,?_,?_⟩
  · simp [u,hi.2]
  · change shellLayerVertex m top (u d) = _
    rw [hLast]
  · exact fun k hk => shellLayerVertex_valid (hU k hk) top
  · exact fun k hk => shellLayerVertex_adj hm (hU k (by omega)) (hU (k+1) (by omega)) top (hStep k hk)

end SpatialMomentNormals
