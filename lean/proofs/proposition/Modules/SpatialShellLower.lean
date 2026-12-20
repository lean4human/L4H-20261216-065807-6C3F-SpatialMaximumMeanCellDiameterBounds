import SpatialShellUpper

namespace SpatialMomentNormals

def shellCycleDistance (m i j : ℕ) : ℕ :=
  let d := (i-j)+(j-i)
  min d (m-d)

private theorem shellCycleDistance_step {m i j t : ℕ}
    (hi : 1 ≤ i ∧ i ≤ m) (hj : 1 ≤ j ∧ j ≤ m) (ht : 1 ≤ t ∧ t ≤ m)
    (h : cycleNeighbors m i j) :
    shellCycleDistance m i t ≤ shellCycleDistance m j t+1 ∧
      shellCycleDistance m j t ≤ shellCycleDistance m i t+1 := by
  rcases h with h | h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    simp only [shellCycleDistance,min_def] <;> split_ifs <;> omega

def shellPotential (m : ℕ) (u : ShellIndex) : ℕ :=
  shellCycleDistance m u.2 (m/2+2) + if m%2=1 ∧ u.1=false then 1 else 0

private theorem potential_cross {m i j : ℕ} (hm : 4 ≤ m)
    (hi : 2 ≤ i ∧ i < m) (hj : 1 ≤ j ∧ j ≤ m)
    (h : shellCrossNeighbors m i j) :
    shellPotential m (false,i) ≤ shellPotential m (true,j)+1 ∧
      shellPotential m (true,j) ≤ shellPotential m (false,i)+1 := by
  have ht : 1 ≤ m/2+2 ∧ m/2+2 ≤ m := by omega
  by_cases hOdd : m%2=1
  · simp [shellPotential,hOdd]
    rcases h with rfl | ⟨hi2,hj1⟩ | ⟨hiE,hjE⟩
    · omega
    · subst i j
      simp only [shellCycleDistance,min_def]
      split_ifs <;> omega
    · subst j
      simp only [shellCycleDistance,min_def]
      split_ifs <;> omega
  · simp only [shellPotential,hOdd,false_and,ite_false,add_zero]
    rcases h with rfl | ⟨hi2,hj1⟩ | ⟨hiE,hjE⟩
    · omega
    · exact shellCycleDistance_step (by omega) hj ht (Or.inr (Or.inl (by omega)))
    · exact shellCycleDistance_step (by omega) hj ht (Or.inl (by omega))

theorem shellPotential_step {m : ℕ} (hm : 4 ≤ m) {u v : ShellIndex}
    (hu : shellIndexValid m u) (hv : shellIndexValid m v)
    (he : shellNeighbors m u v) : shellPotential m u ≤ shellPotential m v+1 := by
  rcases u with ⟨p,i⟩
  rcases v with ⟨q,j⟩
  have hi := shellLayerVertex_index_bounds hu
  have hj := shellLayerVertex_index_bounds hv
  have ht : 1 ≤ m/2+2 ∧ m/2+2 ≤ m := by omega
  cases p <;> cases q
  · have hStep : cycleNeighbors m i j := by
      have h : i+1=j ∨ j+1=i := by simpa [shellNeighbors] using he
      exact h.imp_right Or.inl
    have h := (shellCycleDistance_step hi hj ht hStep).1
    simpa [shellPotential,Nat.add_right_comm] using
      Nat.add_le_add_right h (if m%2=1 then 1 else 0)
  · exact (potential_cross hm (by simpa [shellIndexValid] using hu) hj
      (by simpa [shellNeighbors] using he)).1
  · exact (potential_cross hm (by simpa [shellIndexValid] using hv) hi
      (by simpa [shellNeighbors] using he)).2
  · have h := (shellCycleDistance_step hi hj ht (by simpa [shellNeighbors] using he)).1
    simpa [shellPotential] using h

theorem shellPotential_walk {m : ℕ} (hm : 4 ≤ m) {u v : ShellIndex} {k : ℕ}
    (h : shellWalk m u v k) :
    shellPotential m u ≤ shellPotential m v+k := by
  obtain ⟨w,hU,hV,hValid,hEdge⟩ := h
  have hInd (j : ℕ) (hj : j ≤ k) : shellPotential m (w 0) ≤ shellPotential m (w j)+j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have he := shellPotential_step hm (hValid j (by omega)) (hValid (j+1) hj) (hEdge j (by omega))
      have hI := ih (by omega)
      omega
  simpa [hU,hV] using hInd k le_rfl

/-- A potential changing by at most one per edge exhibits two shell
vertices at distance at least the claimed diameter. -/
theorem shell_walk_lower {m : ℕ} (hm : 4 ≤ m) :
    ∃ u v : ShellIndex, shellIndexValid m u ∧ shellIndexValid m v ∧
      ∀ k, shellWalk m u v k → (m+1)/2 ≤ k := by
  let u : ShellIndex := (decide (m%2=0),2)
  let v : ShellIndex := (true,m/2+2)
  have hu : shellIndexValid m u := by
    simp [shellIndexValid,u]
    split_ifs <;> omega
  have hv : shellIndexValid m v := by simp [shellIndexValid,v]; omega
  have hU : shellPotential m u = (m+1)/2 := by
    simp only [shellPotential,u,shellCycleDistance,min_def]
    by_cases h : m%2=0
    · simp [h]
      split_ifs <;> omega
    · have hOdd : m%2=1 := by omega
      simp [hOdd]
      split_ifs <;> omega
  have hV : shellPotential m v = 0 := by simp [shellPotential,v,shellCycleDistance]
  refine ⟨u,v,hu,hv,fun k hk => ?_⟩
  have he := shellPotential_walk hm hk
  rw [hU,hV,zero_add] at he
  exact he

end SpatialMomentNormals
