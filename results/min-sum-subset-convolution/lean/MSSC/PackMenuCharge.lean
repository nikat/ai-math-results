import MSSC.PackDeckSize

/-! The exact reciprocal-probability term survives in the global
charge, including all repeated block multiplicities. -/
namespace MSSC.Edition2.Rows.Deck
open Covering

variable {d : Deck}

theorem Balanced.region (h : d.Balanced) (u : Word)
    (size : (trimWord d.q d.D u).length ≤ d.R) :
    classCount u ≤ (d.base^(2+3*(6*d.D))*classCount (trimWord d.q d.D u))^d.s := by
  apply Nat.le_trans (mass_enlarge size (h.larger u size))
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_left
  unfold base
  have := h.ratio
  have := h.two
  omega

theorem blocks (d : Deck) :
    classCount d.H ^ d.t.b ≤ (classCount d.H ^ d.core.b)^d.s * 3^d.E := by
  have e : d.used.b + d.extra.b = d.t.b := d.used_le.complete.2.2.2
  have le : d.extra.b * d.H.length ≤ d.E := by rw [← d.extra_size,Task.sizes]; omega
  conv => lhs; rw [← e,Nat.pow_add]
  rw [← Nat.pow_mul,Nat.mul_comm d.core.b]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Nat.pow_le_pow_left (classCount_le_three _) _)
  rw [← Nat.pow_mul,Nat.mul_comm]
  exact Nat.pow_le_pow_right (by decide) le

theorem Balanced.fees (h : d.Balanced) :
    d.t.fee d.H ≤ (d.base^((2+3*(6*d.D))*3) * d.core.fee d.H)^d.s * 3^d.E := by
  have size := d.good_size
  rw [Task.sizes] at size
  have a := h.region d.t.g (show d.core.g.length ≤ d.R by omega)
  have b := h.region d.t.y (show d.core.y.length ≤ d.R by omega)
  have c := h.region d.t.z (show d.core.z.length ≤ d.R by omega)
  rw [Task.fees,Task.fees]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a b) c) d.blocks)
  rw [Nat.pow_mul _ _ 3]
  simp only [Nat.mul_pow,core,Task.core]
  have three (x : Nat) : x^3 = x*x*x := by rw [Nat.pow_succ,Nat.pow_two]
  rw [three,Nat.mul_pow,Nat.mul_pow]
  exact Nat.le_of_eq (by ac_rfl)

theorem Balanced.table (h : d.Balanced) :
    d.menu.length * d.core.fee d.H ≤
      d.base^(d.D0+3)*classCount (d.core.all d.H) := by
  apply Nat.le_trans (table_bound _ d.menu_size)
  apply Nat.mul_le_mul_right
  have pos := h.positive
  have hx : d.R+1 ≤ d.base := by unfold base; omega
  have hy : 4*d.R+2 ≤ d.base := by unfold base; omega
  have hz : d.R ≤ d.base := by omega
  rw [Nat.add_comm d.D0,Nat.pow_add,Nat.pow_succ _ 2]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hx _) hy) (Nat.pow_le_pow_left hz _)

theorem contraction (d : Deck) :
    classCount (d.core.all d.H)^d.s ≤ classCount (d.t.all d.H) := by
  have h := (d.used_le.total d.H).mass
  apply Nat.le_trans _ h
  rw [used,classCount_perm (Task.repeat_total ..)]
  exact mass_repeat ..

theorem Balanced.factor (h : d.Balanced) :
    (d.menu.length^d.s)*d.t.fee d.H ≤
      d.base^d.waste * classCount (d.t.all d.H) * 3^d.E := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ h.fees)
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [← Nat.mul_pow,Nat.mul_left_comm]
  have a := Nat.mul_le_mul_left (d.base^((2+3*(6*d.D))*3)) h.table
  apply Nat.le_trans (Nat.pow_le_pow_left a d.s)
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.mul_pow,← Nat.pow_mul,Nat.add_comm _ (d.D0+3)]
  exact Nat.mul_le_mul_left _ d.contraction

theorem Balanced.count (h : d.Balanced) :
    d.count * d.t.fee d.H ≤ d.q^d.R *
      (2^d.q * 3^(2*d.E) * d.base^d.waste) * classCount (d.t.all d.H) := by
  have a := Nat.mul_le_mul_left ((d.q^d.R*2^d.q)*3^d.E) h.factor
  rw [Nat.two_mul,Nat.pow_add]
  apply Nat.le_trans _ (Nat.le_trans a _)
  · unfold Deck.count; exact Nat.le_of_eq (by ac_rfl)
  · exact Nat.le_of_eq (by ac_rfl)

end MSSC.Edition2.Rows.Deck
