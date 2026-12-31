import MSSC.PackMixedMap

/-! Discrete profiles for the fixed-letter implementation. A positive
multiplier N scales the denominator 10^12 to the block scale. The
program is defined on every triple, including the all-zero triple. -/
namespace MSSC.Edition2

theorem Reads.min {I : Type} {S : Scope I} {a b : I → Nat}
    (u : Reads S a) (v : Reads S b) : Reads S (fun x => Min.min (a x) (b x)) :=
  (u.ite_le v u v).congr fun _ => by split <;> omega

namespace Profile

def roundedCount (D : Design) (p : Point → Nat) (i l j : Nat) :=
  (i+l+j) * p (numer D i l j) / divisor i l j

def copies (D : Design) (N i l j : Nat) :=
  Min.min (i+l+j) (roundedCount D Point.lam i l j / (N*scale))

def width (D : Design) (i l j : Nat) :=
  Min.min (i+l+j) (roundedCount D Point.t i l j)

def zoneI (D : Design) (N i l j : Nat) :=
  i - roundedCount D Point.eta i l j - roundedCount D Point.x i l j -
    copies D N i l j * (N*((recipe D).z1+(recipe D).x1))

def zoneJ (D : Design) (N i l j : Nat) :=
  j - roundedCount D Point.y i l j - copies D N i l j * (N*((recipe D).z2+(recipe D).x2))

def zoneL (D : Design) (N i l j : Nat) :=
  l - roundedCount D Point.z i l j - copies D N i l j * (N*(recipe D).z3)

def outerU (D : Design) (i l j : Nat) := if central i l j then (recipe D).nearA else outerA
def outerV (D : Design) (i l j : Nat) := if central i l j then (recipe D).nearB else outerB

def length (D : Design) (N i l j : Nat) :=
  zoneI D N i l j + zoneJ D N i l j + zoneL D N i l j

theorem length_le (D : Design) (N i l j : Nat) : length D N i l j ≤ i+l+j := by
  unfold length zoneI zoneJ zoneL
  omega

variable {I : Type} {S : Scope I} {i l j : I → Nat}

theorem fields (D : Design) (N : Nat) (x : Reads S i) (y : Reads S l) (z : Reads S j) :
    Reads S (fun a => zoneI D N (i a) (l a) (j a)) ∧
    Reads S (fun a => zoneJ D N (i a) (l a) (j a)) ∧
    Reads S (fun a => zoneL D N (i a) (l a) (j a)) ∧
    Reads S (fun a => outerU D (i a) (l a) (j a)) ∧
    Reads S (fun a => outerV D (i a) (l a) (j a)) ∧
    Reads S (fun a => copies D N (i a) (l a) (j a)) ∧
    Reads S (fun a => width D (i a) (l a) (j a)) := by
  obtain ⟨X,Y,Z,T,L,E⟩ := coordinates
  have n := (x.add y).add z
  have b := n.min ((rounded D L x y z).div (.const _ (N*scale)))
  have t := n.min (rounded D T x y z)
  exact ⟨((x.sub (rounded D E x y z)).sub (rounded D X x y z)).sub
      (b.mul (.const _ (N*((recipe D).z1+(recipe D).x1)))),
    (z.sub (rounded D Y x y z)).sub (b.mul (.const _ (N*((recipe D).z2+(recipe D).x2)))),
    (y.sub (rounded D Z x y z)).sub (b.mul (.const _ (N*(recipe D).z3))),
    centre x y z (.const _ _) (.const _ _),centre x y z (.const _ _) (.const _ _),b,t⟩

end Profile
end MSSC.Edition2
