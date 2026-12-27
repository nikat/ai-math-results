import Masks
import Small
namespace Grundy.Pack
set_option autoImplicit false
set_option maxHeartbeats 2200000
structure Row where
  a : Nat
  b : Nat

def empty : Row := ⟨0,0⟩
def Row.bits (r : Row) (n : Nat) := (r.a.testBit n, r.b.testBit n)
def Row.left (r : Row) (s : Nat) : Row := ⟨r.a <<< s, r.b <<< s⟩
def Row.right (r : Row) (s : Nat) : Row := ⟨r.a >>> s, r.b >>> s⟩
def Row.diff (r t : Row) := (r.a ^^^ t.a) ||| (r.b ^^^ t.b)
def Row.same (r t : Row) := (r.diff t == 0)
def tag (v : Nat) := (v == 0 || v == 2, v == 1 || v == 2)
def Row.zero (r : Row) := r.a ^^^ (r.a &&& r.b)
def Row.one (r : Row) := r.b ^^^ (r.a &&& r.b)
def Row.two (r : Row) := r.a &&& r.b
def advance (m : Nat) (p q r : Row) : Row :=
  let a := m &&& (p.zero ||| q.zero ||| r.zero)
  let b := a &&& (p.one ||| q.one ||| r.one)
  let c := b &&& (p.two ||| q.two ||| r.two)
  ⟨(m ^^^ a) ||| (b ^^^ c), (a ^^^ b) ||| (b ^^^ c)⟩

def law (l d i : Nat) (prev cur : Row) :=
  cur.same (advance (live l d i) prev (cur.left (sq d)) (prev.left (sq d)))

theorem clean_bit {a m : Nat} (h : (a &&& m == 0) = true)
    {n : Nat} (e : m.testBit n = true) : a.testBit n = false := by
  have g := congrArg (fun z : Nat => z.testBit n) (beq_iff_eq.mp h)
  simpa [Nat.testBit_and,e] using g

theorem diff_bit {r s : Row} {n : Nat} (h : (r.diff s).testBit n = false) :
    r.bits n = s.bits n := by
  simp only [Row.diff,Nat.testBit_or,Nat.testBit_xor,Row.bits] at *
  revert h
  generalize r.a.testBit n = a
  generalize s.a.testBit n = b
  generalize r.b.testBit n = c
  generalize s.b.testBit n = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem same_bit {r s : Row} (h : r.same s = true) (n : Nat) :
    r.bits n = s.bits n := by
  apply diff_bit
  rw [show r.diff s = 0 from beq_iff_eq.mp h,Nat.zero_testBit]

theorem left_bit (r : Row) {n s : Nat} (h : s ≤ n) : (r.left s).bits n = r.bits (n-s) := by
  simp [Row.left,Row.bits,Nat.testBit_shiftLeft,h]
theorem right_bit (r : Row) (n s : Nat) : (r.right s).bits n = r.bits (s+n) := by
  simp [Row.right,Row.bits,Nat.testBit_shiftRight]

abbrev Pair := Bool × Bool
def nextBit (z : Bool) (p q r : Pair) : Pair :=
  let f := fun t : Pair => t.1 ^^ (t.1 && t.2)
  let g := fun t : Pair => t.2 ^^ (t.1 && t.2)
  let h := fun t : Pair => t.1 && t.2
  let a := z && (f p || f q || f r)
  let b := a && (g p || g q || g r)
  let c := b && (h p || h q || h r)
  ((z ^^ a) || (b ^^ c), (a ^^ b) || (b ^^ c))

theorem advance_bit (m n : Nat) (p q r : Row) :
    (advance m p q r).bits n = nextBit (m.testBit n) (p.bits n) (q.bits n) (r.bits n) := by
  simp only [advance,Row.bits,Row.zero,Row.one,Row.two,nextBit,
    Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and]

theorem inactive (p q r : Pair) : nextBit false p q r = tag 4 := by
  simp [nextBit,tag]

theorem active (p q r : Nat) : nextBit true (tag p) (tag q) (tag r) = tag (mex p q r) := by
  have H : ∀ a b c : Fin 5, nextBit true (tag a.val) (tag b.val) (tag c.val) =
      tag (mex a.val b.val c.val) := by decide +kernel
  have t := H ⟨min p 4,by omega⟩ ⟨min q 4,by omega⟩ ⟨min r 4,by omega⟩
  have cut (x : Nat) (k : Nat) (hk : k ≤ 2) : (min x 4 == k) = (x == k) :=
    Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; omega)
  simp only [mex,tag,bne,cut _ 0 (by decide),cut _ 1 (by decide),cut _ 2 (by decide)] at t ⊢
  exact t

structure Frame where
  row : Row
  mask : Nat
def Frame.read (f : Frame) (n : Nat) : Nat :=
  if f.mask.testBit n then
    if f.row.a.testBit n then (if f.row.b.testBit n then 2 else 0)
    else (if f.row.b.testBit n then 1 else 3)
  else 4

theorem decode {f : Frame} {n v : Nat} (hv : v ≤ 4)
    (bit : f.row.bits n = tag v) (on : f.mask.testBit n = true ↔ v ≠ 4) :
    f.read n = v := by
  have a := congrArg Prod.fst bit
  have b := congrArg Prod.snd bit
  simp only [Row.bits,tag] at a b
  unfold Frame.read
  rw [a,b]
  by_cases m : f.mask.testBit n = true
  · have h := on.mp m
    simp only [m,if_true,Bool.or_eq_true,beq_iff_eq]
    (repeat' split) <;> omega
  · have h := mt on.mpr m; rw [if_neg m]; omega
end Grundy.Pack
