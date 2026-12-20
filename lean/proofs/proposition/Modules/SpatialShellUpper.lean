import SpatialShellPaths

namespace SpatialMomentNormals

private theorem layer_vertex_top (m j : ℕ) : shellLayerVertex m true j = (true,j) := by
  simp [shellLayerVertex]

private theorem layer_vertex_old {m i : ℕ} (hi : 2 ≤ i ∧ i < m) :
    shellLayerVertex m false i = (false,i) := by
  simp [shellLayerVertex,show i ≠ 1 by omega,show i ≠ m by omega]

private theorem layer_vertex_one (m : ℕ) (top : Bool) : shellLayerVertex m top 1 = (true,1) := by
  simp [shellLayerVertex]

private theorem forwards_sum {m i j : ℕ} (hi : 1 ≤ i ∧ i ≤ m)
    (hj : 1 ≤ j ∧ j ≤ m) (hne : i ≠ j) :
    shellForward m i j + shellForward m j i = m := by
  unfold shellForward
  split_ifs <;> omega

theorem shell_layer_walk_half {m i j : ℕ} (hm : 4 ≤ m)
    (hi : 1 ≤ i ∧ i ≤ m) (hj : 1 ≤ j ∧ j ≤ m) (top : Bool) :
    ∃ k ≤ m/2, shellWalk m (shellLayerVertex m top i) (shellLayerVertex m top j) k := by
  by_cases hSame : i=j
  · subst j
    exact ⟨0,Nat.zero_le _,shellWalk_zero (shellLayerVertex_valid hi top)⟩
  · have hSum := forwards_sum hi hj hSame
    by_cases hForward : shellForward m i j ≤ m/2
    · exact ⟨_,hForward,shell_forward_walk hm hi hj top⟩
    · exact ⟨_,by omega,shellWalk_reverse (shell_forward_walk hm hj hi top)⟩

private theorem shell_old_top_upper {m i j : ℕ} (hm : 4 ≤ m)
    (hi : 2 ≤ i ∧ i < m) (hj : 1 ≤ j ∧ j ≤ m) :
    ∃ k ≤ (m+1)/2, shellWalk m (false,i) (true,j) k := by
  have hi' : 1 ≤ i ∧ i ≤ m := by omega
  have hRung : shellWalk m (false,i) (true,i) 1 := by
    apply shellWalk_edge
    · simpa [shellIndexValid] using hi
    · simpa [shellIndexValid] using hi'
    · simp [shellNeighbors,shellCrossNeighbors]
  let f := shellForward m i j
  let r := shellForward m j i
  by_cases hf : f+1 ≤ (m+1)/2
  · have h := shellWalk_append hRung (by
      simpa only [layer_vertex_top] using shell_forward_walk hm hi' hj true)
    exact ⟨1+f,by omega,h⟩
  · by_cases hr : r+1 ≤ (m+1)/2
    · have h := shellWalk_append hRung (by
        simpa only [layer_vertex_top] using shellWalk_reverse (shell_forward_walk hm hj hi' true))
      exact ⟨1+r,by omega,h⟩
    · have hne : i ≠ j := by
        intro he
        have hZero : f=0 := by simp [f,shellForward,he]
        omega
      have hSum : f+r=m := forwards_sum hi' hj hne
      have h1 : 1 ≤ (1 : ℕ) ∧ 1 ≤ m := by omega
      by_cases hIJ : i ≤ j
      · have hj' : j > 1 := by omega
        have hL : shellWalk m (false,i) (true,1) (shellForward m 1 i) := by
          simpa only [layer_vertex_old hi,layer_vertex_one] using
            shellWalk_reverse (shell_forward_walk hm h1 hi' false)
        have hR : shellWalk m (true,1) (true,j) (shellForward m j 1) := by
          simpa only [layer_vertex_top] using shellWalk_reverse (shell_forward_walk hm hj h1 true)
        have hLength : shellForward m 1 i+shellForward m j 1=r := by
          simp only [shellForward,r]
          split_ifs <;> omega
        exact ⟨_,by omega,shellWalk_append hL hR⟩
      · have hL : shellWalk m (false,i) (true,1) (shellForward m i 1) := by
          simpa only [layer_vertex_old hi,layer_vertex_one] using shell_forward_walk hm hi' h1 false
        have hR : shellWalk m (true,1) (true,j) (shellForward m 1 j) := by
          simpa only [layer_vertex_top] using shell_forward_walk hm h1 hj true
        have hLength : shellForward m i 1+shellForward m 1 j=f := by
          simp only [shellForward,f]
          split_ifs <;> omega
        exact ⟨_,by omega,shellWalk_append hL hR⟩

/-- Between layers, a shortest arc can use a shared boundary vertex when
crossing a direct rung would add a step beyond the diameter bound. -/
theorem shell_walk_upper {m : ℕ} (hm : 4 ≤ m) {u v : ShellIndex}
    (hu : shellIndexValid m u) (hv : shellIndexValid m v) :
    ∃ k ≤ (m+1)/2, shellWalk m u v k := by
  rcases u with ⟨p,i⟩
  rcases v with ⟨q,j⟩
  have hi := shellLayerVertex_index_bounds hu
  have hj := shellLayerVertex_index_bounds hv
  cases p <;> cases q
  · have hI : 2 ≤ i ∧ i < m := by simpa [shellIndexValid] using hu
    have hJ : 2 ≤ j ∧ j < m := by simpa [shellIndexValid] using hv
    obtain ⟨k,hk,hPath⟩ := shell_layer_walk_half hm hi hj false
    exact ⟨k,by omega,by simpa only [layer_vertex_old hI,layer_vertex_old hJ] using hPath⟩
  · exact shell_old_top_upper hm (by simpa [shellIndexValid] using hu) hj
  · obtain ⟨k,hk,hPath⟩ := shell_old_top_upper hm (by simpa [shellIndexValid] using hv) hi
    exact ⟨k,hk,shellWalk_reverse hPath⟩
  · obtain ⟨k,hk,hPath⟩ := shell_layer_walk_half hm hi hj true
    exact ⟨k,by omega,by simpa only [layer_vertex_top] using hPath⟩

end SpatialMomentNormals
