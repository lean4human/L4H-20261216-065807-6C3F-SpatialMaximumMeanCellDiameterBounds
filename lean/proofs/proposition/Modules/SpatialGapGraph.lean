import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace SpatialMomentNormals

abbrev GapEndpoints := Bool × Bool × Bool

def gapStart (consecutive : Bool) : ℕ := if consecutive then 1 else 2

/-- Coordinates of the three selected endpoints after removing the unused
sample positions between gaps. -/
def representativeEndpoints (ab bc : Bool) (v : GapEndpoints) : ℕ × ℕ × ℕ :=
  (v.1.toNat, gapStart ab + v.2.1.toNat, gapStart ab + gapStart bc + v.2.2.toNat)

def representativeVertex (ab bc : Bool) (v : GapEndpoints) : Bool :=
  let q := representativeEndpoints ab bc v
  decide (q.1 < q.2.1 ∧ q.2.1 < q.2.2)

def representativeRoots (ab bc : Bool) (v : GapEndpoints) : Finset ℕ :=
  let q := representativeEndpoints ab bc v
  {q.1,q.2.1,q.2.2}

def representativeAdjacent (ab bc : Bool) (x y : GapEndpoints) : Bool :=
  decide (((representativeRoots ab bc x) ∩ (representativeRoots ab bc y)).card = 2)

def endpointChoices : List GapEndpoints :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem mem_endpointChoices (v : GapEndpoints) : v ∈ endpointChoices := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- Check whether an endpoint choice can be reached within a given number
of edges, searching the eight choices in the fixed list. -/
def representativeReach (ab bc : Bool) (x y : GapEndpoints) : ℕ → Bool
  | 0 => decide (x = y)
  | k+1 => decide (x = y) || endpointChoices.any (fun z =>
      representativeVertex ab bc z && representativeAdjacent ab bc x z &&
        representativeReach ab bc z y k)

def representativeDiameter (ab bc : Bool) : ℕ := 3-ab.toNat-bc.toNat

theorem representative_diameter_checked (ab bc : Bool) :
    (∀ x y : GapEndpoints, representativeVertex ab bc x = true →
      representativeVertex ab bc y = true →
      representativeReach ab bc x y (representativeDiameter ab bc) = true) ∧
    (∃ x y : GapEndpoints, representativeVertex ab bc x = true ∧
      representativeVertex ab bc y = true ∧
      representativeReach ab bc x y (representativeDiameter ab bc - 1) = false) := by
  cases ab <;> cases bc <;> decide

theorem representative_vertex_count (ab bc : Bool) :
    (endpointChoices.filter (representativeVertex ab bc)).length =
      if ab && bc then 4 else if ab || bc then 6 else 8 := by
  cases ab <;> cases bc <;> decide

end SpatialMomentNormals
