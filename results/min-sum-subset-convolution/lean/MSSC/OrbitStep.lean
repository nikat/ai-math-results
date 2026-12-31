import MSSC.Rows

/-! Split a linear mask into its leading column and the remaining map.
At a pivot, one leading bit is forced by each tail address. -/
namespace MSSC.RAM.Flow.OrbitK

variable {n t : Nat} (D : Mask.Addr (t+1) → Fin n → Bool)

def col (j : Fin n) := D (.cons true (Mask.zeroAddr t)) j

def rest (a : Mask.Addr t) (j : Fin n) := D (.cons false a) j

def reduced (p : Fin n) (a : Mask.Addr t) (j : Fin n) := D (.cons (rest D a p) a) j

private theorem translate_zero_left (a : Mask.Addr t) :
    Mask.translate (Mask.zeroAddr t) a = a := by
  induction a with
  | nil => rfl
  | cons b a ih => rw [Mask.zeroAddr,Mask.translate,Mask.addBit,ih]

variable (lin : Mask.LinearMask D)
include lin

theorem rest_linear : Mask.LinearMask (rest D) :=
  fun a b j => lin (.cons false a) (.cons false b) j

theorem reduced_linear (p : Fin n) : Mask.LinearMask (reduced D p) := by
  intro a b j
  rw [reduced,rest_linear D lin a b p]
  exact lin (.cons (rest D a p) a) (.cons (rest D b p) b) j

theorem cons_eq (b : Bool) (a : Mask.Addr t) (j : Fin n) :
    D (.cons b a) j = Mask.addBit (b && col D j) (rest D a j) := by
  cases b with
  | false => rfl
  | true =>
    have eq := lin (.cons true (Mask.zeroAddr t)) (.cons false a) j
    rw [Mask.translate,translate_zero_left] at eq
    exact eq

theorem reduced_eq (p : Fin n) (a : Mask.Addr t) (j : Fin n) :
    reduced D p a j = Mask.addBit (rest D a p && col D j) (rest D a j) :=
  cons_eq D lin _ _ _

theorem pivot_eq (p : Fin n) (hp : col D p = true) (b : Bool) (a : Mask.Addr t) :
    D (.cons b a) p = false ↔ b = rest D a p := by
  rw [cons_eq D lin,hp,Bool.and_true]
  cases b <;> cases rest D a p <;> decide

end MSSC.RAM.Flow.OrbitK
