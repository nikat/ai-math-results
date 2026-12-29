import HeapBounds.Seven

/-! All ranks are zero-based from the bottom. The two triple flags
are kept in physical order, even in the undirected mixed case. -/
namespace HeapBounds.Seven.Path

def winner (b : Block) := b.known || decide (b.first.root > b.other.root)
def selected (b : Block) := if winner b then b.first else b.other
def leaf (b : Block) :=
  let t := selected b
  if t.known || decide (t.first > t.other) then t.first else t.other

def flags (b : Block) :=
  4 * b.known.toNat + 2 * b.first.known.toNat + b.other.known.toNat

def shapeCheck (w : List Nat) :=
  let b := build w
  b.root == 6 && (selected b).root == 5 && 1 ≤ leaf b && leaf b ≤ 4

def sample (m : Nat) (side : Bool) :=
  (inputs.map build).filter (fun b => flags b == m && winner b == side)

def moments (m : Nat) (side : Bool) :=
  let s := sample m side
  (s.length,(s.map leaf).sum)

def table := (List.range 8).map fun m => (moments m false,moments m true)

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

theorem paths : inputs.all shapeCheck = true := by decide +kernel

theorem moments_table : table =
    [((960,2880),(960,2880)), ((480,1440),(480,1440)),
     ((480,1440),(480,1440)), ((240,720),(240,720)),
     ((0,0),(0,0)), ((0,0),(0,0)), ((0,0),(480,1440)), ((0,0),(240,720))] := by
  decide +kernel

end HeapBounds.Seven.Path
#print axioms HeapBounds.Seven.Path.paths
#print axioms HeapBounds.Seven.Path.moments_table
