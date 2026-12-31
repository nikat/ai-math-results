import MSSC.PackMembership

/-! The left pairs agree on the mask and are disjoint elsewhere.
The exact weight of an accepted pair depends only on its two
membership totals. -/
namespace MSSC.Edition2.Binary.Site
open Mask

def paired : Local Bool := fun d x y => if d then x == y else !(x && y)

def letter (p : Local Bool) (D U : Nat) :=
  times (mark (neg p) D) (mark p U)

theorem prod_letter {m : Nat} (p : Local Bool) (D U : Nat) (a x y : Addr m) :
    prod (letter p D U) a x y = D^(m-hits p a x y)*U^(hits p a x y) := by
  have := complement p a x y
  rw [letter,prod_times,prod_mark,prod_mark,
    show hits (neg p) a x y = m-hits p a x y by omega]

def leftSite (D U V : Nat) : Local Nat :=
  times (check paired) (times (letter fst D U) (letter snd D V))

def leftWeight (i j l D U V : Nat) :=
  D^(j+l)*U^i*(D^(i+j)*V^l)

def leftTest (i l : Nat) {m : Nat} (a x y : Addr m) :=
  prod (check paired) a x y == 1 && weight x == i && weight y == l

theorem left_formula (D U V : Nat) :
    (⟨factor (leftSite D U V) false,factor (leftSite D U V) true⟩ : Weights) =
    left D U V := by
  simp [factor,leftSite,left,letter,times,mark,neg,fst,snd,paired,check]
  ac_rfl

theorem left_le (i j l D U V : Nat) (a : Addr (i+j+l)) :
    pairs (leftTest i l a) * ↑(leftWeight i j l D U V) ≤ (left D U V).score a := by
  rw [← left_formula]
  apply count_le
  intro x y h
  simp only [leftTest,Bool.and_eq_true,beq_iff_eq] at h
  rw [leftSite,prod_times,h.1.1,Nat.one_mul,prod_times,prod_letter,prod_letter,
    fst_count,snd_count,h.1.2,h.2,show i+j+l-i = j+l by omega,
    show i+j+l-l = i+j by omega]
  rfl

theorem left_pos (i j l D U V : Nat) (p : 0 < D) (u : 0 < U) (v : 0 < V) :
    0 < leftWeight i j l D U V :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos p) (Nat.pow_pos u))
    (Nat.mul_pos (Nat.pow_pos p) (Nat.pow_pos v))

end MSSC.Edition2.Binary.Site
