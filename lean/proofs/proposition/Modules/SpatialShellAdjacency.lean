import SpatialShellGraph
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace SpatialMomentNormals

def cycleNeighbors (m i j : ℕ) : Prop :=
  i+1=j ∨ j+1=i ∨ (i=1 ∧ j=m) ∨ (j=1 ∧ i=m)

def shellCrossNeighbors (m old top : ℕ) : Prop :=
  old=top ∨ (old=2 ∧ top=1) ∨ (old+1=m ∧ top=m)

def shellNeighbors (m : ℕ) (u v : Bool × ℕ) : Prop :=
  if u.1 then
    if v.1 then cycleNeighbors m u.2 v.2 else shellCrossNeighbors m v.2 u.2
  else
    if v.1 then shellCrossNeighbors m u.2 v.2 else u.2+1=v.2 ∨ v.2+1=u.2

private theorem card_triple_inter (T : Finset ℕ) {a b c : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (({a,b,c} : Finset ℕ) ∩ T).card =
      (if a ∈ T then 1 else 0)+(if b ∈ T then 1 else 0)+(if c ∈ T then 1 else 0) := by
  rw [← Finset.filter_mem_eq_inter,Finset.card_filter,
    Finset.sum_insert (by simp [hab,hac] : a ∉ ({b,c} : Finset ℕ)),
    Finset.sum_insert (by simp [hbc] : b ∉ ({c} : Finset ℕ)),
    Finset.sum_singleton]
  ac_rfl

/-- The two paths of shell vertices meet the first and last cut vertices.
The remaining edges connect the two copies at each common index. -/
theorem shellNeighbors_iff_labels {m : ℕ} (hm : 4 ≤ m) {u v : Bool × ℕ}
    (hu : shellIndexValid m u) (hv : shellIndexValid m v) :
    shellNeighbors m u v ↔ (shellLabelSet m u ∩ shellLabelSet m v).card = 2 := by
  rcases u with ⟨p,i⟩
  rcases v with ⟨q,j⟩
  cases p <;> cases q <;>
    simp only [shellIndexValid,shellNeighbors,shellLabelSet,cycleNeighbors,shellCrossNeighbors,
      Bool.false_eq_true,ite_false,ite_true] at hu hv ⊢ <;>
    (try split_ifs) <;>
    rw [card_triple_inter _ (by omega) (by omega) (by omega)] <;>
    simp only [Finset.mem_insert,Finset.mem_singleton] <;>
    split_ifs <;> simp_all <;> omega

theorem shellLabelSet_injective {m : ℕ} (hm : 4 ≤ m) {u v : Bool × ℕ}
    (hu : shellIndexValid m u) (hv : shellIndexValid m v)
    (hEq : shellLabelSet m u = shellLabelSet m v) : u = v := by
  rcases u with ⟨p,i⟩
  rcases v with ⟨q,j⟩
  have hMem (k : ℕ) : k ∈ shellLabelSet m (p,i) ↔ k ∈ shellLabelSet m (q,j) := by rw [hEq]
  cases p <;> cases q <;>
    simp only [shellIndexValid,shellLabelSet,
      Bool.false_eq_true,ite_false,ite_true] at hu hv hMem
  · have hi := hMem i
    have hj := hMem j
    simp at hi hj
    congr
    omega
  · have h := hMem (m+1)
    split_ifs at h <;> simp [Finset.mem_insert,Finset.mem_singleton] at h <;> omega
  · have h := hMem (m+1)
    split_ifs at h <;> simp [Finset.mem_insert,Finset.mem_singleton] at h <;> omega
  · have hi := hMem i
    have hj := hMem j
    have hOne := hMem 1
    have hEnd := hMem m
    by_cases hi' : i = m <;> by_cases hj' : j = m <;>
      simp [hi',hj',Finset.mem_insert,Finset.mem_singleton] at hi hj hOne hEnd <;>
      congr <;> omega

end SpatialMomentNormals
