import SpatialGapGraph
import SpatialThreeGapEdges

namespace SpatialMomentNormals

def normalizedGapLength (a b : ℕ) : ℕ := gapStart (decide (a+1 = b))

private theorem normalizedGapLength_bounds {a b : ℕ} (h : a < b) :
    1 ≤ normalizedGapLength a b ∧ normalizedGapLength a b ≤ 2 ∧
      a + normalizedGapLength a b ≤ b := by
  unfold normalizedGapLength gapStart
  by_cases he : a+1 = b
  · simp [he]
  · simp [he]
    omega

def expandGapIndex (a b c j : ℕ) : ℕ :=
  let d := normalizedGapLength a b
  let e := normalizedGapLength b c
  if j ≤ 1 then a+j else if j ≤ d+1 then b+(j-d) else c+(j-(d+e))

theorem strictMono_expandGapIndex {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    StrictMono (expandGapIndex a b c) := by
  intro i j hij
  have hd := normalizedGapLength_bounds hab
  have he := normalizedGapLength_bounds hbc
  simp only [expandGapIndex]
  split <;> split <;> repeat' first | omega | split

private theorem expand_first_gap (a b c : ℕ) (x : Bool) :
    expandGapIndex a b c x.toNat = a+x.toNat := by
  cases x <;> simp [expandGapIndex]

private theorem expand_second_gap {a b c : ℕ} (hab : a < b) (x : Bool) :
    expandGapIndex a b c (normalizedGapLength a b+x.toNat) = b+x.toNat := by
  have hd := normalizedGapLength_bounds hab
  have hOne : normalizedGapLength a b = 1 → a+1 = b := by
    unfold normalizedGapLength gapStart
    by_cases he : a+1 = b <;> simp [he]
  have hx : x.toNat ≤ 1 := by cases x <;> decide
  by_cases h : normalizedGapLength a b+x.toNat ≤ 1
  · have he : normalizedGapLength a b = 1 := by omega
    rw [expandGapIndex]
    simp only [h,ite_true]
    have hn := hOne he
    omega
  · have h' : normalizedGapLength a b+x.toNat ≤ normalizedGapLength a b+1 := by omega
    rw [expandGapIndex]
    simp [h,h']

private theorem expand_third_gap {a b c : ℕ} (hab : a < b) (hbc : b < c) (x : Bool) :
    expandGapIndex a b c (normalizedGapLength a b+normalizedGapLength b c+x.toNat) = c+x.toNat := by
  have hd := normalizedGapLength_bounds hab
  have he := normalizedGapLength_bounds hbc
  have hOne : normalizedGapLength b c = 1 → b+1 = c := by
    unfold normalizedGapLength gapStart
    by_cases he : b+1 = c <;> simp [he]
  have h : ¬ normalizedGapLength a b+normalizedGapLength b c+x.toNat ≤ 1 := by omega
  by_cases h' : normalizedGapLength a b+normalizedGapLength b c+x.toNat ≤ normalizedGapLength a b+1
  · have he' : normalizedGapLength b c = 1 := by omega
    have hn := hOne he'
    rw [expandGapIndex]
    simp only [h,h',ite_false,ite_true]
    omega
  · rw [expandGapIndex]
    simp [h,h']

def actualEndpoints (a b c : ℕ) (x : GapEndpoints) : ℕ × ℕ × ℕ :=
  (a+x.1.toNat,b+x.2.1.toNat,c+x.2.2.toNat)

private theorem expand_endpoints {a b c : ℕ} (hab : a < b) (hbc : b < c) (x : GapEndpoints) :
    let n := representativeEndpoints (decide (a+1=b)) (decide (b+1=c)) x
    let q := actualEndpoints a b c x
    expandGapIndex a b c n.1 = q.1 ∧ expandGapIndex a b c n.2.1 = q.2.1 ∧
      expandGapIndex a b c n.2.2 = q.2.2 :=
  ⟨expand_first_gap a b c x.1,expand_second_gap hab x.2.1,expand_third_gap hab hbc x.2.2⟩

theorem representativeVertex_iff_actual_order {a b c : ℕ} (hab : a < b) (hbc : b < c) (x : GapEndpoints) :
    representativeVertex (decide (a+1=b)) (decide (b+1=c)) x = true ↔
      (actualEndpoints a b c x).1 < (actualEndpoints a b c x).2.1 ∧
        (actualEndpoints a b c x).2.1 < (actualEndpoints a b c x).2.2 := by
  have hMono := strictMono_expandGapIndex hab hbc
  have ⟨hA,hB,hC⟩ := expand_endpoints hab hbc x
  rw [← hA,← hB,← hC,hMono.lt_iff_lt,hMono.lt_iff_lt]
  simp [representativeVertex]

/-- Removing unused sample positions preserves the exact intersection
count of any two endpoint triples. -/
theorem representativeAdjacent_iff_actual_intersection {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (x y : GapEndpoints) :
    let v := actualEndpoints a b c x
    let w := actualEndpoints a b c y
    representativeAdjacent (decide (a+1=b)) (decide (b+1=c)) x y = true ↔
      (({v.1,v.2.1,v.2.2} : Finset ℕ) ∩ {w.1,w.2.1,w.2.2}).card = 2 := by
  let ab := decide (a+1=b)
  let bc := decide (b+1=c)
  let f : ℕ ↪ ℕ := ⟨expandGapIndex a b c,(strictMono_expandGapIndex hab hbc).injective⟩
  have hMap (z : GapEndpoints) :
      (representativeRoots ab bc z).map f =
        {(actualEndpoints a b c z).1,(actualEndpoints a b c z).2.1,(actualEndpoints a b c z).2.2} := by
    have ⟨hA,hB,hC⟩ := expand_endpoints hab hbc z
    simp only [representativeRoots,Finset.map_insert,Finset.map_singleton]
    change {expandGapIndex a b c (representativeEndpoints ab bc z).1,
      expandGapIndex a b c (representativeEndpoints ab bc z).2.1,
      expandGapIndex a b c (representativeEndpoints ab bc z).2.2} = _
    rw [hA,hB,hC]
  dsimp only
  rw [← hMap x,← hMap y,← Finset.map_inter,Finset.card_map]
  simp [representativeAdjacent,ab,bc]

end SpatialMomentNormals
