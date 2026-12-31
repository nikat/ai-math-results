import MSSC.ProfileRateVertex

/-! Seven work and four peak-space estimates, in common units. The
first three central rows are the cancelled forms in the manuscript.
The exterior rows use the entropy of the two global masses for the
cover and the cardinality bound in place of the address entropy. -/

namespace MSSC.Edition2.Profile
namespace Costs

open Coordinate Charge Formula

def pos (u : Lin) := dot u (int 1)
def negCost (u : Lin) := dot u (-(int 1))

def anchor (r : Ray) (u v w : Lin) :=
  gain u v w (Lin.get r u) (Lin.get r v) (Lin.get r w)

def linearMask (p q : ℕ) : Charge :=
  dot g (maskBase p q) + dot A (-(log p scale)) + dot C (-(log q scale))

def timeFee (D : Design) := dot count (-(int (D.timeRate * (full/rateUnit))))
def spaceFee (D : Design) := dot count (-(int (D.spaceRate * (full/rateUnit))))

def caps (d : Recipe) : List Charge :=
  [pos t + negCost a, pos t + loss x y 0 + dot lam (-d.HX)]

def common (D : Design) (d : Recipe) (r : Ray) (cover : Charge) : List Charge :=
  let s := anchor r (x+y) z 0
  let b := anchor r B a 0
  let cells := anchor r A B C + dot lam d.HZ + s
  let k := x+y+Lin.mul d.sumX lam
  let m := g+Lin.mul d.sumZ lam
  let n := Lin.mul full count
  [cover + b + pos a + pos n + negCost g + dot lam (-d.Q) + timeFee D,
   cover + dot m (log 5 2) + pos dY + dot lam d.HX + pos t + timeFee D,
   cover + cells + timeFee D,
   cover + pos n + pos k + timeFee D,
   cells + dot lam d.Q + spaceFee D,
   dot lam (int d.phi) + pos dY + pos k + spaceFee D,
   dot m (log 3 1) + spaceFee D,
   pos n + pos k + spaceFee D]

def center (D : Design) (d : Recipe) : List Charge :=
  let r := uniform d
  let hp := anchor r (p1 d) (p2 d) (p3 d)
  let cover := hp + loss A B C + loss x y z + dot lam (-(d.HZ + d.HX))
  let dense := hp + loss A C 0 + loss (x+y) z 0 +
    dot lam (int d.phi - d.HH + d.HX) + pos dY
  let moving := hp + anchor r A C 0 + negCost a + loss x y 0 +
    dot lam (d.M1 - d.HZ - d.HX) + pos t
  let left := hp + loss A B C + linearMask d.nearA d.nearB + pos t + dot lam (-int d.r)
  caps d ++
    [dense + timeFee D, dense + pos a + negCost t + dot lam (-int d.W) + timeFee D,
     moving + timeFee D, left + timeFee D] ++ common D d r cover

def exterior (D : Design) (d : Recipe) : List Charge :=
  let r := outerAnchor d
  let cover := anchor r g dY 0 + loss A x 0 + loss B y 0 + loss C z 0
  let b := anchor r B a 0
  let s := anchor r (x+y) z 0
  let ac := anchor r A C 0
  caps d ++
    [cover + b + pos a + pos dY + pos (x+y) + negCost t + timeFee D,
     cover + b + ac + ac + negCost a + s + pos t + timeFee D,
     cover + linearMask outerA outerB + anchor r x y z + pos t + timeFee D] ++
    common D d r cover

def centralTests (D : Design) (d : Recipe) : Bool :=
  test (center D d) (uniform d) && test (center D d) (cutE d d.e) &&
  test (center D d) (cutF d d.f)

def exteriorTests (D : Design) (d : Recipe) : Bool :=
  test (exterior D d) (cutE d edgeE) && test (exterior D d) (cutF d edgeF) &&
  test (exterior D d) (endE d) && test (exterior D d) (endF d)

def audited (D : Design) : Prop :=
  let d := recipe D
  d.testLocal ∧ matchesAll d ∧ centralTests D d = true ∧ exteriorTests D d = true

instance (D : Design) : Decidable (audited D) := by
  unfold audited
  dsimp only
  infer_instance

end Costs
end MSSC.Edition2.Profile
