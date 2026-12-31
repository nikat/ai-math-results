import MSSC.ProfileRateLocal

/-! Coordinates in a common integral scale. A unit ray has mass 3L²,
where L = 10^12 is the denominator of the local designs. The variable
lam is stored in units of 3L, so it multiplies local integer rates
without an intervening division. -/

namespace MSSC.Edition2.Profile
open Lin

def full : ℕ := 3*scale*scale

def vertex (d : Recipe) (i j l : ℕ) (p : Point) : Ray
  | .A => i - (3*scale*p.x + 3*p.lam*d.h1 + 3*scale*p.eta)
  | .B => j - (3*scale*p.y + 3*p.lam*d.h2)
  | .C => l - (3*scale*p.z + 3*p.lam*d.z3)
  | .x => 3*scale*p.x
  | .y => 3*scale*p.y
  | .z => 3*scale*p.z
  | .lam => 3*p.lam
  | .t => 3*scale*p.t
  | .eta => 3*scale*p.eta
  | .count => 1

def uniform (d : Recipe) := vertex d (scale^2) (scale^2) (scale^2) d.u

def cutE (d : Recipe) (p : Point) :=
  vertex d (113*(scale^2/125)) (131*(scale^2/125)) (131*(scale^2/125)) p

def cutF (d : Recipe) (p : Point) :=
  vertex d (119*(scale^2/125)) (137*(scale^2/125)) (119*(scale^2/125)) p

def endE (d : Recipe) := vertex d 0 (full/2) (full/2) limitE
def endF (d : Recipe) := vertex d 0 full 0 limitF

/-- Only used for tangent slopes. The coefficients at f and e are
0.26370 and 0.73630 respectively. -/
def outerAnchor (d : Recipe) : Ray :=
  let Q := scale^2/12500000
  vertex d ((26370*119 + 73630*113)*Q) ((26370*137 + 73630*131)*Q)
    ((26370*119 + 73630*131)*Q)
    ⟨100780000000,87658000000,189109000000,0,0,0⟩

namespace Coordinate
def A := atAxis .A
def B := atAxis .B
def C := atAxis .C
def x := atAxis .x
def y := atAxis .y
def z := atAxis .z
def t := atAxis .t
def lam := atAxis .lam
def eta := atAxis .eta
def count := atAxis .count
def a := A + C
def dY := x + y + z
def g := A + B + C
def p1 (d : Recipe) := A + x + mul d.h1 lam + eta
def p2 (d : Recipe) := B + y + mul d.h2 lam
def p3 (d : Recipe) := C + z + mul d.z3 lam

/-- Recover the complete profile. This check also verifies that none
of the natural-number subtractions in the vertex data have truncated. -/
def matchesPoint (d : Recipe) (r : Ray) (i j l : ℕ) (p : Point) : Prop :=
  get r (p1 d) = i ∧ get r (p2 d) = j ∧ get r (p3 d) = l ∧
  r .x = 3*scale*p.x ∧ r .y = 3*scale*p.y ∧ r .z = 3*scale*p.z ∧
  r .t = 3*scale*p.t ∧ r .eta = 3*scale*p.eta ∧ r .lam = 3*p.lam ∧
  r .count = 1 ∧ r .lam ≤ 3*scale

instance (d : Recipe) (r : Ray) (i j l : ℕ) (p : Point) :
    Decidable (matchesPoint d r i j l p) := by unfold matchesPoint; infer_instance

def matchesAll (d : Recipe) : Prop :=
  matchesPoint d (uniform d) (scale^2) (scale^2) (scale^2) d.u ∧
  matchesPoint d (cutE d d.e) (113*(scale^2/125)) (131*(scale^2/125))
    (131*(scale^2/125)) d.e ∧
  matchesPoint d (cutF d d.f) (119*(scale^2/125)) (137*(scale^2/125))
    (119*(scale^2/125)) d.f ∧
  matchesPoint d (cutE d edgeE) (113*(scale^2/125)) (131*(scale^2/125))
    (131*(scale^2/125)) edgeE ∧
  matchesPoint d (cutF d edgeF) (119*(scale^2/125)) (137*(scale^2/125))
    (119*(scale^2/125)) edgeF ∧
  matchesPoint d (endE d) 0 (full/2) (full/2) limitE ∧
  matchesPoint d (endF d) 0 full 0 limitF

instance (d : Recipe) : Decidable (matchesAll d) := by unfold matchesAll; infer_instance
end Coordinate
end MSSC.Edition2.Profile
