import SpatialTwoGapVertices
import SpatialGapNormalization

namespace SpatialMomentNormals

def capRepresentativeValid (a b : ℕ) (v : GapEndpoints) : Prop :=
  a+v.2.1.toNat < b+v.2.2.toNat ∧ (v.1=false ∨ 1 < a+v.2.1.toNat)

def capRepresentativeLabels (m a b : ℕ) (v : GapEndpoints) : Finset ℕ :=
  twoGapLabels m (a+v.2.1.toNat) (b+v.2.2.toNat) (!v.1)

private theorem first_flag (a : ℕ) : decide (a=1) = decide (0+1=a) := by
  by_cases h : a=1
  · have he : 0+1=a := by omega
    simp [h,he]
  · have he : ¬ 0+1=a := by omega
    simp [h,he]

theorem capRepresentative_valid_iff {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (v : GapEndpoints) :
    representativeVertex (decide (a=1)) (decide (a+1=b)) v = true ↔
      capRepresentativeValid a b v := by
  rw [first_flag,
    representativeVertex_iff_actual_order (show 0 < a by omega) hab]
  rcases v with ⟨p,q,t⟩
  cases p <;> simp [capRepresentativeValid,actualEndpoints] <;> omega

theorem capRepresentative_adj_iff {m a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b < m)
    (u v : GapEndpoints) :
    representativeAdjacent (decide (a=1)) (decide (a+1=b)) u v = true ↔
      (capRepresentativeLabels m a b u ∩ capRepresentativeLabels m a b v).card = 2 := by
  let swap : ℕ ≃ ℕ := Equiv.swap 0 (m+1)
  have hSwap (k : ℕ) (hk : 1 ≤ k ∧ k ≤ m) : swap k = k :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hSet (x : GapEndpoints) :
      ({x.1.toNat,a+x.2.1.toNat,b+x.2.2.toNat} : Finset ℕ).map swap.toEmbedding =
        capRepresentativeLabels m a b x := by
    have hTwo : 1 ≤ a+x.2.1.toNat ∧ a+x.2.1.toNat ≤ m := by
      have h : x.2.1.toNat ≤ 1 := by cases x.2.1 <;> decide
      omega
    have hThree : 1 ≤ b+x.2.2.toNat ∧ b+x.2.2.toNat ≤ m := by
      have h : x.2.2.toNat ≤ 1 := by cases x.2.2 <;> decide
      omega
    simp only [Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding,hSwap _ hTwo,hSwap _ hThree]
    rcases x with ⟨r,s,t⟩
    cases r
    · ext y
      simp [swap,capRepresentativeLabels,twoGapLabels]
      tauto
    · simp [hSwap 1 (by omega),capRepresentativeLabels,twoGapLabels]
  have hRep := representativeAdjacent_iff_actual_intersection (show 0 < a by omega) hab u v
  dsimp only at hRep
  rw [first_flag,hRep]
  simp only [actualEndpoints,zero_add]
  rw [← hSet u,← hSet v,← Finset.map_inter,Finset.card_map]

theorem capRepresentative_labels_injective {m a b : ℕ} (hab : a < b)
    (hb : b < m) {u v : GapEndpoints} (hu : capRepresentativeValid a b u)
    (hv : capRepresentativeValid a b v)
    (hEq : capRepresentativeLabels m a b u = capRepresentativeLabels m a b v) : u = v := by
  rcases u with ⟨p,i,j⟩
  rcases v with ⟨q,k,l⟩
  have bnd (z : Bool) : z.toNat ≤ 1 := by cases z <;> decide
  have hmA : a+i.toNat ≤ m := by have := bnd i; omega
  have hmB : b+j.toNat ≤ m := by have := bnd j; omega
  have hma : a+k.toNat ≤ m := by have := bnd k; omega
  have hmb : b+l.toNat ≤ m := by have := bnd l; omega
  have hMem (t : ℕ) : t ∈ capRepresentativeLabels m a b (p,i,j) ↔
      t ∈ capRepresentativeLabels m a b (q,k,l) := by rw [hEq]
  cases p <;> cases q <;> simp [capRepresentativeValid] at hu hv
  · have heA := hMem (a+i.toNat)
    have hea := hMem (a+k.toNat)
    have heB := hMem (b+j.toNat)
    have heb := hMem (b+l.toNat)
    simp [capRepresentativeLabels,twoGapLabels] at heA hea heB heb
    have hA : i.toNat = k.toNat := by omega
    have hB : j.toNat = l.toNat := by omega
    congr
    · cases i <;> cases k <;> simp_all
    · cases j <;> cases l <;> simp_all
  · have he := hMem (m+1)
    simp [capRepresentativeLabels,twoGapLabels] at he
    omega
  · have he := hMem (m+1)
    simp [capRepresentativeLabels,twoGapLabels] at he
    omega
  · have heA := hMem (a+i.toNat)
    have hea := hMem (a+k.toNat)
    have heB := hMem (b+j.toNat)
    have heb := hMem (b+l.toNat)
    simp [capRepresentativeLabels,twoGapLabels] at heA hea heB heb
    have hA : i.toNat = k.toNat := by omega
    have hB : j.toNat = l.toNat := by omega
    congr
    · cases i <;> cases k <;> simp_all
    · cases j <;> cases l <;> simp_all

end SpatialMomentNormals
