import MSSC.PackOrders

/-! Exact overhead parameters for the small-column cover. D is the
allowed deviation, R the column height. Every bound is independent of
the three varying ordinary histograms. -/
namespace MSSC.Edition2.Rows.Deck
open Covering

variable (d : Deck)

structure Balanced : Prop where
  two : 2 ≤ d.D
  ratio : 2*d.D ≤ d.R
  loss : (d.q-d.s)*d.R ≤ d.q*d.D

def spare (H : Word) := (9+H.length)*2

def base := 32*d.R

def waste := (d.D0+3+(2+3*(6*d.D))*3) * d.s

theorem q_le (h : 0 < d.R) : d.q ≤ d.n :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ h) d.lo

variable {d}

theorem Balanced.positive (h : d.Balanced) : 0 < d.R := by
  have := h.two
  have := h.ratio
  omega

theorem Balanced.half (h : d.Balanced) : d.q ≤ d.s*2 := by
  have u := Nat.mul_le_mul_left 2 h.loss
  have v := Nat.mul_le_mul_left d.q h.ratio
  rw [Nat.mul_left_comm 2 d.q] at u
  have w := Nat.le_trans u v
  rw [← Nat.mul_assoc] at w
  have := Nat.le_of_mul_le_mul_right w h.positive
  omega

theorem Balanced.small (h : d.Balanced) : d.D0 ≤ spare d.H * d.D := by
  have g := d.t.core_gap (D:=d.D) d.H d.pos d.lo
  apply Nat.le_trans g
  rw [spare,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by have := h.two; omega)

theorem Balanced.extras (h : d.Balanced) : d.E ≤ (spare d.H+2)*(d.D*d.q) := by
  have a : d.n < d.R*d.q+d.q := d.hi
  have b : d.s*d.D0 ≤ d.q*(spare d.H*d.D) := Nat.mul_le_mul d.kept h.small
  have e : d.s*d.D0 + d.s*d.core.size d.H = d.s*d.R := by
    rw [← Nat.mul_add,D0,Nat.sub_add_cancel d.good_size]
  have w := h.loss
  rw [Nat.sub_mul,Nat.mul_comm d.q d.R,Nat.mul_comm d.q d.D] at w
  rw [Nat.mul_comm d.q,Nat.mul_assoc] at b
  have k := Nat.le_mul_of_pos_left d.q d.dev
  rw [Nat.add_mul]
  unfold E
  omega

theorem Balanced.larger (h : d.Balanced) (u : Word)
    (size : (trimWord d.q d.D u).length ≤ d.R) (c : Tint) :
    u.count c ≤ d.s * ((trimWord d.q d.D u).count c + 6*d.D) := by
  have cap := Nat.le_trans (List.count_le_length (a:=c)) size
  rw [trimWord,spell_count] at cap ⊢
  have a := Nat.mul_le_mul_left (d.q-d.s) cap
  have b := Nat.le_trans a h.loss
  rw [Nat.sub_mul] at b
  have v := Nat.mul_le_mul_right d.D h.half
  rw [Nat.mul_assoc] at v
  have le := trim_upper (D:=d.D) (u.count c) d.pos
  rw [Nat.mul_add,Nat.mul_add] at le
  rw [Nat.mul_add,Nat.mul_left_comm d.s 6]
  rw [Nat.mul_left_comm d.s 2] at v
  have x := Nat.mul_le_mul_left d.q h.two
  omega

end MSSC.Edition2.Rows.Deck
