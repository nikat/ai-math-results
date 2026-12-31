import MSSC.PackJoinRecover

/-! Exact lengths, with zero length for an incompatible quota.
The arithmetic works also for empty prefixes and empty kernels. -/
namespace MSSC.Edition2.Masks.Join
open Covering.Quota

structure Slice where
  n : Nat
  i : Nat
  j : Nat
  l : Nat
  d : Nat
  k : Nat

namespace Slice

variable (p : Slice)

def h := ones p.n (common p.d p.k)
def b := ones p.n (fixed p.n p.d p.k)
def r := ones p.n (vacant p.n p.d p.k)
def s := ones p.n (mobile p.n p.d p.k)
def u := p.i-p.h
def v := p.j-p.b
def left := if p.h + p.u = p.i then
    if p.h + (p.r - p.u) = p.l then ways p.r p.u else 0 else 0
def right := if p.b + p.v = p.j then ways p.s p.v else 0

def X (a : Nat) := pick p.n (vacant p.n p.d p.k) p.u a
def Y (a : Nat) := pick p.n (mobile p.n p.d p.k) p.v a

def E (a : Nat) := first p.d p.k (p.X a)
def O (a : Nat) := other p.n p.d p.k (p.X a)
def J (a : Nat) := second p.n p.d p.k (p.Y a)
def H := common p.d p.k
def I (a c : Nat) := remainder p.n (p.O a) (p.J c)
def D (c : Nat) := change p.n p.d (p.J c)

def leftNo (e : Nat) := number p.n (vacant p.n p.d p.k) p.u (leftIndex p.n p.d e)
def rightNo (j : Nat) := number p.n (mobile p.n p.d p.k) p.v (rightIndex p.d j)

variable {p} {a c : Nat}

theorem quotasL (h : a < p.left) : p.h+p.u=p.i ∧ p.h+(p.r-p.u)=p.l ∧ a < ways p.r p.u := by
  unfold left at h
  split at h <;> first | omega | split at h <;> omega

theorem quotasR (h : c < p.right) : p.b+p.v=p.j ∧ c < ways p.s p.v := by
  unfold right at h
  split at h <;> omega

theorem validX (h : a < p.left) : Fits p.n (vacant p.n p.d p.k) p.u (p.X a) :=
  pick_fits (quotasL h).2.2

theorem validY (h : c < p.right) : Fits p.n (mobile p.n p.d p.k) p.v (p.Y c) :=
  pick_fits (quotasR h).2

variable (small : p.k < 2^p.n)
include small

theorem validL (h : a < p.left) :
    p.E a < 2^p.n ∧ p.O a < 2^p.n ∧ ones p.n (p.E a) = p.i ∧ ones p.n (p.O a) = p.l ∧
    Left p.n p.d (p.E a) (p.O a) ∧ keyLeft p.n p.d (p.E a) (p.O a) = p.k ∧ p.leftNo (p.E a) = a := by
  have x := validX h
  have eq := left_code small x.1 x.2.1
  refine ⟨first_lt small x.1 _,other_lt small x.1 _,?_,?_,left_ok x.2.1,eq.1,?_⟩
  · rw [E,← union_count (left_union x.2.1),x.2.2]
    exact (quotasL h).1
  · rw [O,← union_count (other_union x.2.1),(x.split (vacant_lt small _)).2.2.2]
    exact (quotasL h).2.1
  · rw [leftNo,E,eq.2]
    exact number_pick (quotasL h).2.2

theorem validR (h : c < p.right) :
    p.J c < 2^p.n ∧ p.H < 2^p.n ∧ ones p.n (p.J c) = p.j ∧ Right p.n p.d (p.J c) p.H ∧
      keyRight p.n p.d (p.J c) p.H = p.k ∧ p.rightNo (p.J c) = c := by
  have y := validY h
  have eq := right_code small y.1 y.2.1
  refine ⟨second_lt small y.1 _,common_lt small _,?_,right_ok y.2.1,eq.1,?_⟩
  · rw [J,← union_count (right_union y.2.1),y.2.2]
    exact (quotasR h).1
  · rw [rightNo,J,eq.2]
    exact number_pick (quotasR h).2

theorem matched (dimension : p.n=p.i+p.j+p.l) (ha : a < p.left) (hc : c < p.right) :
    Apart p.n (p.O a) (p.J c) ∧ p.I a c < 2^p.n ∧ ones p.n (p.I a c) = p.i ∧
      p.E a = p.I a c ^^^ p.D c := by
  have x := validX ha
  have y := validY hc
  have l := validL small ha
  have r := validR small hc
  have z : Apart p.n (p.O a) (p.J c) := avoid x.2.1 y.2.1
  refine ⟨z,remainder_lt l.2.1 r.1,?_,move small x.1 y.1 x.2.1 y.2.1⟩
  have e := remainder_count z
  rw [l.2.2.2.1,r.2.2.1,dimension] at e
  unfold I
  rw [dimension];omega

end Slice
end MSSC.Edition2.Masks.Join
