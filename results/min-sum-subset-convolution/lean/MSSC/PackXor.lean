import MSSC.PackOffset
import MSSC.PackDigits

/-! Binary mask translation by arithmetic instructions only. -/
namespace MSSC.Edition2
open Mask RAM.Flow.Butterfly

theorem high_bit {n : Nat} (b : Bool) (a : Addr n) :
    (offset (.cons b a)).testBit n = b := by
  cases b with
  | false => exact Nat.testBit_lt_two_pow (offset_lt a)
  | true =>
    rw [offset,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (offset_lt a)]
    rfl

theorem low_bit {n j : Nat} (b : Bool) (a : Addr n) (lt : j < n) :
    (offset (.cons b a)).testBit j = (offset a).testBit j := by
  cases b with
  | false => rfl
  | true => exact Nat.testBit_two_pow_add_gt lt _

theorem xor_offset {n : Nat} (a b : Addr n) :
    offset (translate a b) = offset a ^^^ offset b := by
  induction a with
  | nil => cases b; rfl
  | @cons n u a ih =>
    cases b with
    | cons v b =>
      rw [translate]
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases lt : j < n
      · rw [Nat.testBit_xor,low_bit _ _ lt,low_bit _ _ lt,low_bit _ _ lt,ih,Nat.testBit_xor]
      by_cases eq : j = n
      · subst j
        rw [Nat.testBit_xor,high_bit,high_bit,high_bit]
        cases u <;> cases v <;> rfl
      have all (x : Addr (n+1)) : offset x < 2^j :=
        Nat.lt_of_lt_of_le (offset_lt _) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow (all _),Nat.testBit_lt_two_pow (Nat.xor_lt_two_pow (all _) (all _))]

theorem bit_tally (v m : Nat) :
    tally (fun i => ↑(2^i*(v/2^i%2) : Nat)) m = ↑(v%2^m) := by
  induction m with
  | zero => simp [tally]
  | succ i ih =>
    rw [tally,ih,Nat.pow_succ,← Int.natCast_add,Nat.add_comm]
    have eq := Nat.div_add_mod (v%(2^i*2)) (2^i)
    rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod] at eq
    rw [eq]

theorem xor_digit (a b i : Nat) :
    (a ^^^ b)/2^i%2 = (a/2^i%2 + b/2^i%2)%2 := by
  have h := Nat.testBit_xor a b i
  simp only [Nat.testBit_eq_decide_div_mod_eq] at h
  by_cases l : a/2^i%2 = 1 <;> by_cases r : b/2^i%2 = 1 <;> simp [l,r] at h <;> omega

theorem Reads.xor {I : Type} {S : Scope I} {a b m : I → Nat}
    (A : Reads S a) (B : Reads S b) (M : Reads S m) (cap : Poly S.n m)
    (left : ∀ x, a x < 2^m x) (right : ∀ x, b x < 2^m x) :
    Reads S (fun x => a x ^^^ b x) := by
  let f := fun x i => (↑(2^i*((a x ^^^ b x)/2^i%2) : Nat) : Int)
  have ctx := View.pick S m
  have idx : Poly (S.pick m).n (fun i => i.2.val) :=
    (cap.view ctx).le fun _ => Nat.le_of_lt (Fin.isLt _)
  have lower := ((A.view ctx).bit M.index idx).add ((B.view ctx).bit M.index idx)
  have bit := lower.mod (.const _ 2)
  have term := ((Reads.const (S.pick m) 2).power M.index idx).mul bit
  have body : Read (S.pick m) (fun i => f i.1 i.2.val) := by
    apply Read.congr term
    intro i
    dsimp only [f]
    rw [xor_digit]
  apply ((Read.tally (f:=f) M body).read cap).congr
  intro x
  dsimp only [f]
  rw [bit_tally,Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (left x) (right x))]

end MSSC.Edition2
