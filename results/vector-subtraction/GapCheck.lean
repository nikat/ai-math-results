import Bulk
namespace Grundy.Pack
set_option autoImplicit false
set_option maxHeartbeats 2500000
def stepSize := sq 101
-- Discard the last two slots of each 51-slot block, after the optional shift.
def shorten : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, z => join (49*stepSize) z (shorten k (z >>> (51*stepSize)))

def align (z : Nat) :=
  join (10*stepSize) z (shorten 6 (z >>> (10*stepSize)))

def aligned (f : Frame) : Frame :=
  ⟨⟨align f.row.a,align f.row.b⟩,align f.mask⟩

def mark (i : Nat) := (i-10)%49
def grow (i : Nat) := i+2*((i-10)/49)
def jump (hi : Bool) := if hi then 2 else 0
def offset (lo : Bool) := if lo then 4 else 0
def splitAt (z s : Nat) (hi : Bool) : Bool :=
  if hi then decide (s+7 ≤ z) else decide (z ≤ s)

def minX (c : Nat) (lo : Bool) := if lo then 98-2*c else 0
def maxX (c : Nat) (lo : Bool) := if lo then 97 else 86-2*c

def slice (a b v : Bool) (c : Nat) :=
  let q := rect 101 (minX c a) (maxX c a) (minX c b) (maxX c b)
  let strip := if v then seg ((c+7)*stepSize) (49*stepSize) else low ((c+1)*stepSize)
  copies stepSize q 6 &&& strip

-- Collect cut positions on the short block first, then duplicate the result.
def unionOf (z : Nat) (a b u v : Bool) : Nat → Nat
  | 0 => 0
  | c+1 =>
    let prev := unionOf z a b u v c
    if splitAt z c u then prev ||| slice a b v c else prev

def stretch (m : Nat) :=
  (join (10*stepSize) (copies stepSize m 4) (copies (49*stepSize) m 3)) &&& low (304*stepSize)

def shiftBy (a b v : Bool) := offset a + offset b*101 + jump v * stepSize
def both (f : Bool → Bool) := f false && f true

def includeCase (i : Nat) (f g : Frame) (u a b v : Bool) :=
  let mask := stretch (unionOf (mark i) a b u v 43)
  f.agree (aligned (g.right (shiftBy a b v))) mask

def checkGap (p q : Tree) (i : Nat) :=
  let f := frame 49 p i
  both fun u =>
    let g := frame 51 q (grow i + jump u)
    both fun a => both fun b => both fun v => includeCase i f g u a b v

end Grundy.Pack
