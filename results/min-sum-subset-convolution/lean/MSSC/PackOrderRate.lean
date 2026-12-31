import MSSC.PackHeight

/-! The four counters never cost more than the exact type ratio
times a polynomial and 2^(n/K). K can be chosen arbitrarily large
after choosing the local letter. -/
namespace MSSC.Edition2.Rows
open Covering

namespace Deck
variable {d : Deck} {L K : Nat}

def multiplier (H : Word) := 800 + 16 * spare H

def loss (d : Deck) (L : Nat) := d.q+4*d.E+11*L*d.waste

theorem Balanced.waste (h : d.Balanced) : d.waste ≤ (spare d.H+63)*(d.D*d.q) := by
  rw [Deck.waste,← Nat.mul_assoc (spare d.H+63),Nat.add_mul (spare d.H)]
  have a := h.small
  have b := h.two
  exact Nat.mul_le_mul (by omega) d.kept

theorem Balanced.logarithm (h : d.Balanced) (pos : 0 < L) :
    d.loss L ≤ multiplier d.H * (L*(d.D*d.q)) := by
  let X := d.D*d.q
  have a : d.q ≤ L*X :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ d.dev) (Nat.le_mul_of_pos_left _ pos)
  have b : d.E ≤ (spare d.H+2) * (L*X) :=
    Nat.le_trans h.extras (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ pos))
  have c := Nat.mul_le_mul_left (11*L) h.waste
  change _ ≤ 11*L*((spare d.H+63)*X) at c
  rw [Nat.mul_assoc 11 L ((_+63)*X),Nat.mul_left_comm L] at c
  change d.q+4*d.E+11*L*d.waste ≤ multiplier d.H*(L*X)
  rw [multiplier,Nat.add_mul,Nat.mul_assoc 16]
  rw [Nat.add_mul] at b c
  omega

theorem Balanced.slope (h : d.Balanced) (pos : 0 < L)
    (scale : K*multiplier d.H ≤ L) (dim : d.R = L*(L*d.D)) (pk : 0 < K) :
    d.loss L ≤ d.n/K := by
  apply (Nat.le_div_iff_mul_le pk).mpr
  rw [Nat.mul_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (h.logarithm pos))
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ scale)
  apply Nat.le_trans _ d.lo
  rw [dim,Nat.mul_assoc L,Nat.mul_assoc L]
  exact Nat.le_refl _

theorem Balanced.budget (h : d.Balanced) (b : d.base ≤ 2^(11*L)) :
    d.count * d.t.fee d.H ≤ d.q^d.R * 2^(d.loss L) * classCount (d.t.all d.H) := by
  apply Nat.le_trans h.count
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  unfold Deck.loss
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul 2 (11*L)]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_left b _)
  apply Nat.mul_le_mul_left
  rw [show 4*d.E = 2*(2*d.E) by omega,Nat.pow_mul 2 2]
  exact Nat.pow_le_pow_left (by decide) _

end Deck

def scale (K : Nat) (H : Word) := K*Deck.multiplier H + 2

theorem order_bound (t : Task) (H : Word) (K : Nat) (pos : 0 < K)
    (big : height (scale K H) ^ 2 ≤ t.size H) :
    let L := scale K H
    let d := deck t H L (by unfold L scale; omega) big
    d.family.orders.length * t.fee H ≤
      ((t.size H)^d.R * 2^(t.size H/K)) * classCount (t.all H) := by
  let L := scale K H
  have u : 2 ≤ L := by unfold L scale; omega
  let d := deck t H L u big
  have h : d.Balanced := balanced
  have b : d.base ≤ 2^(11*L) := height_bound L (by omega)
  have slope := h.slope (L:=L) (by omega) (K:=K)
    (show K*Deck.multiplier H ≤ L by unfold L scale;omega) (height_eq L) pos
  change d.family.orders.length * d.t.fee d.H ≤
    (d.n^d.R * 2^(d.n/K)) * classCount (d.t.all d.H)
  rw [d.family_length]
  apply Nat.le_trans (h.budget b)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (d.q_le h.positive) _) (Nat.pow_le_pow_right (by decide) slope))

end MSSC.Edition2.Rows
