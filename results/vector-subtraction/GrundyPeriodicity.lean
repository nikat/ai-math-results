import Bands
import Base
import WindowBase

/-! Periodicity in T(2,4m+1). All coordinates and parameters are integers.
The function sg from Game.lean returns the marker 4 outside the quadrant. -/
namespace Grundy
set_option autoImplicit false

/-- Both shifts. The diagonal shift already works at x=p. -/
theorem periodicity (m : Int) (hm : 1 ≤ m) :
    let b := 4*m+1
    let p := 4*b+2
    let r := b*(b+1)+4
    let q := p+r
    (∀ x y : Int, 0 ≤ x → x+2 ≤ y → sg b x y = sg b (x+p) (y+r)) ∧
    (∀ x y : Int, p ≤ x → x ≤ y → y < x+(r-p)+2 →
      sg b x y = sg b (x+q) (y+q)) :=
  periodicity_if Cert.checked Cert.finite_windows m hm

/-- The two lower bounds cannot be decreased for these shifts. -/
theorem sharpness (m : Int) (hm : 1 ≤ m) :
    let b := 4*m+1
    let p := 4*b+2
    let r := b*(b+1)+4
    let q := p+r
    let z := (b+2)*(2*m+1)+b-1
    sg b z (z+1) = 1 ∧ sg b (z+p) (z+1+r) = 3 ∧
    sg b (p-1) r = 2 ∧ sg b (p-1+q) (r+q) = 3 :=
  sharpness_if Cert.checked Cert.finite_sharp m hm

/-- Conjecture 3 for a=2, stated with the original lower bound X₀=p+q. -/
theorem conjecture3_a2 (m : Int) (hm : 1 ≤ m) :
    let b := 4*m+1
    let p := 4*b+2
    let r := b*(b+1)+4
    let q := p+r
    (∀ x y : Int, 0 ≤ x → x+2 ≤ y → sg b x y = sg b (x+p) (y+r)) ∧
    (∀ x y : Int, p+q ≤ x → x ≤ y → y < x+(r-p)+2 →
      sg b x y = sg b (x+q) (y+q)) := by
  have t := periodicity m hm
  refine ⟨t.1,?_⟩
  intro x y hx hy hd
  have pos := Int.mul_nonneg (show 0 ≤ 4*m+1 by omega) (show 0 ≤ 4*m+1+1 by omega)
  exact t.2 x y (by omega) hy hd

theorem periodicity_nat
    (m : Nat) (hm : 1 ≤ m) (G : Nat → Nat → Nat) (hg : IsSG (4*m+1) G) :
    let b := 4*m+1
    let p := 4*b+2
    let r := b*(b+1)+4
    let q := p+r
    (∀ x y, x+2 ≤ y → G (x+p) (y+r) = G x y) ∧
    (∀ x y, p ≤ x → x ≤ y → y < x+(r-p)+2 → G (x+q) (y+q) = G x y) :=
  periodicity_nat_if Cert.checked Cert.finite_windows m hm G hg

theorem sharpness_nat
    (m : Nat) (hm : 1 ≤ m) (G : Nat → Nat → Nat) (hg : IsSG (4*m+1) G) :
    let b := 4*m+1
    let p := 4*b+2
    let r := b*(b+1)+4
    let q := p+r
    let z := (b+2)*(2*m+1)+b-1
    G z (z+1) = 1 ∧ G (z+p) (z+1+r) = 3 ∧
    G (p-1) r = 2 ∧ G (p-1+q) (r+q) = 3 :=
  sharpness_nat_if Cert.checked Cert.finite_sharp m hm G hg

/-- Necessary and sufficient lower bounds for the specified shifts.
In the second equivalence the band width is kept fixed at r-p+2. -/
theorem thresholds
    (m : Nat) (hm : 1 ≤ m) (G : Nat → Nat → Nat) (hg : IsSG (4*m+1) G) (D X₀ : Nat) :
    let b := 4*m+1
    let p := 4*b+2
    let r := b*(b+1)+4
    let q := p+r
    ((∀ x y, x+D ≤ y → G (x+p) (y+r) = G x y) ↔ 2 ≤ D) ∧
    ((∀ x y, X₀ ≤ x → x ≤ y → y < x+(r-p)+2 → G (x+q) (y+q) = G x y) ↔ p ≤ X₀) :=
  thresholds_if Cert.checked Cert.finite_windows Cert.finite_sharp m hm G hg D X₀

/-- The least lower threshold on x for the entire band 0 ≤ y-x ≤ D.
This includes all finite widths, with no restriction on D. -/
theorem diagonal_thresholds
    (m : Nat) (hm : 1 ≤ m) (G : Nat → Nat → Nat) (hg : IsSG (4*m+1) G) (D X₀ : Nat) :
    let b := 4*m+1
    let p := 4*b+2
    let r := b*(b+1)+4
    let q := p+r
    (∀ x y, X₀ ≤ x → x ≤ y → y ≤ x+D → G (x+q) (y+q) = G x y) ↔ diagonalStart m D ≤ X₀ :=
  diagonal_thresholds_if Cert.checked Cert.finite_windows m hm G hg D X₀

#print axioms diagonal_thresholds
#print axioms thresholds
#print axioms periodicity_nat
#print axioms sharpness_nat
#print axioms periodicity
#print axioms sharpness
#print axioms conjecture3_a2
end Grundy
