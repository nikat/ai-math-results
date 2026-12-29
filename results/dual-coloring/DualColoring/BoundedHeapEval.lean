import DualColoring.BoundedHeap
import DualColoring.BoundedBase

/-!
# Scalar and handle instructions on the finite heap

The third operand is a representable upper bound. Clipping to that bound
after saturated arithmetic gives the same result as clipping the
mathematical value directly. Only the pair constructor allocates cells.
-/
namespace DualColoring.Uniform.Bounded.Heap
open Machine (Val Op put)

variable {w : Nat}

def slots : Op → Nat
  | .pair => 2
  | _ => 0

private def smaller (x y : Word w) := if x ≤ y then x else y

private theorem smaller_val (x y : Word w) :
    (smaller x y).val = min x.val y.val := by
  simp only [smaller, Fin.le_def]
  split
  · rw [Nat.min_eq_left ‹_›]
  · rw [Nat.min_eq_right (Nat.le_of_not_le ‹_›)]

private theorem clip (x : Nat) (z : Word w) :
    min (min x (2^w-1)) z.val = min x z.val := by
  rw [Nat.min_assoc, Nat.min_eq_right (by omega : z.val ≤ 2^w-1)]

private def bit (b : Bool) : Handle w := .num (if b then 1 else 0)

def eval (S : Store w) (x y z : Handle w) (op : Op) : Store w × Handle w :=
  match op with
  | .plus => (S, .num (smaller (Word.satAdd x.n y.n) z.n))
  | .minus => (S, .num (Word.minus x.n y.n))
  | .times => (S, .num (smaller (Word.satMul x.n y.n) z.n))
  | .quot => (S, .num (Word.quot x.n y.n))
  | .rem => (S, .num (Word.rem x.n y.n))
  | .lt => (S, bit (decide (x.n < y.n)))
  | .le => (S, bit (decide (x.n ≤ y.n)))
  | .eq => (S, bit (x.n == y.n))
  | .band => (S, bit ((x.n != 0) && (y.n != 0)))
  | .bor => (S, bit ((x.n != 0) || (y.n != 0)))
  | .bnot => (S, bit (x.n == 0))
  | .log => (S, .num (Word.log x.n))
  | .pow2 => (S, .num (smaller (Word.satPow x.n) z.n))
  | .pair => mkPair S x y
  | .fst => (S, fst S x)
  | .snd => (S, snd S x)
  | .length => (S, .num x.len)
  | .get => (S, get S x y.n z)
  | .cond => (S, if x.n == 0 then z else y)
  | .empty => (S, empty w)

private theorem beq_val (x y : Word w) :
    (x == y) = (x.val == y.val) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Fin.val_inj]

private theorem bne_zero_val (x : Word w) :
    (x != 0) = (x.val != 0) := by
  simp only [bne, beq_val, Fin.val_zero]

private theorem num_eq {S : Store w} {x : Word w} {a : Nat} (h : x.val = a) :
    Rep S (.num x) (.num a) := h ▸ Rep.num x

private theorem bit_eq {S : Store w} {x a : Bool} (hw : 0 < w) (h : x = a) :
    Rep S (bit x) (put a) := by
  subst a
  cases x with
  | false => exact Rep.num 0
  | true => exact num_eq (Word.one_val hw)

private theorem stay (S : Store w) : Alloc S S 0 := ⟨.refl _,rfl,id⟩

theorem eval_spec {S : Store w} {x y z : Handle w} {u v t : Val}
    (hx : Rep S x u) (hy : Rep S y v) (hz : Rep S z t) (op : Op)
    (room : S.top.val+2 < 2^w) :
    Alloc S (eval S x y z op).1 (slots op) ∧
    Rep (eval S x y z op).1 (eval S x y z op).2 (act u v t op) := by
  have hw : 0 < w := by
    by_cases h : w = 0
    · subst w
      omega
    omega
  cases op with
  | pair => exact mkPair_spec hx hy room
  | fst => exact ⟨stay _, hx.fst⟩
  | snd => exact ⟨stay _, hx.snd⟩
  | get =>
    have h := hx.get y.n hz
    rw [hy.n] at h
    exact ⟨stay _,h⟩
  | empty => exact ⟨stay _, .empty _⟩
  | cond =>
    refine ⟨stay _, ?_⟩
    change Rep S (if x.n == 0 then z else y) (if u.n == 0 then t else v)
    rw [beq_val, Fin.val_zero, hx.n]
    split <;> assumption
  | length => exact ⟨stay _, num_eq hx.len⟩
  | lt | le | eq | band | bor | bnot =>
    simp only [eval,act,Op.act]
    refine ⟨stay _, bit_eq hw ?_⟩
    simp only [Fin.lt_def, Fin.le_def, bne_zero_val, beq_val, Fin.val_zero, hx.n, hy.n]
  | plus | times | pow2 | minus | quot | rem | log =>
    simp only [eval,act,Op.act]
    refine ⟨stay _, num_eq ?_⟩
    simp only [smaller_val, Word.satAdd_val, Word.satMul_val, Word.satPow_val,
      Word.minus_val, Word.quot_val, Word.rem_val, Word.log_val, clip]
    simp only [hx.n, hy.n, hz.n]

end DualColoring.Uniform.Bounded.Heap
