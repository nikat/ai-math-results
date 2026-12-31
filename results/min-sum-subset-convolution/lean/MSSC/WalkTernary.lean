import MSSC.CutWords

/-! Enumerate all legal cuts by ternary digits, starting with the low
trit of the counter and placing it at the high bit of each mask. -/
namespace MSSC.RAM.Flow.Walk
open Covering

def digits : (n : Nat) → Nat → Word n
  | 0,_ => Fin.elim0
  | n+1,t => Fin.lastCases (motive:=fun _ => Fin 3)
      ⟨t%3,Nat.mod_lt _ (by decide)⟩ (digits n (t/3))

theorem digits_last (n t : Nat) :
    digits (n+1) t (Fin.last n) = ⟨t%3,Nat.mod_lt _ (by decide)⟩ := by
  rw [digits,Fin.lastCases_last]

theorem digits_cast (n t : Nat) (i : Fin n) :
    digits (n+1) t i.castSucc = digits n (t/3) i := by
  rw [digits,Fin.lastCases_castSucc]

theorem digits_surj {n : Nat} (w : Word n) : ∃ t, t < 3^n ∧ digits n t = w := by
  induction n with
  | zero => exact ⟨0,Nat.zero_lt_one,by funext i; exact Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨u,hu,eq⟩ := ih (fun i => w i.castSucc)
    let d := w (Fin.last n)
    have small : d.val < 3 := d.isLt
    refine ⟨3*u+d.val,by rw [Nat.pow_succ]; omega,?_⟩
    funext i
    cases i using Fin.lastCases with
    | last =>
      rw [digits_last]
      apply Fin.ext
      exact (Nat.mul_add_mod 3 u d.val).trans (Nat.mod_eq_of_lt small)
    | cast j =>
      rw [digits_cast,Nat.mul_add_div (by decide),Nat.div_eq_of_lt small,Nat.add_zero,eq]

def cut (n t : Nat) : Mixed.Cut n := Covering.decode (digits n t)

theorem cut_valid (n t : Nat) : Valid (cut n t).1 (cut n t).2 := legal_decode _

theorem cut_surj {n : Nat} (i a : Index n) (h : Valid i a) :
    ∃ t, t < 3^n ∧ cut n t = (i,a) := by
  obtain ⟨t,ht,eq⟩ := digits_surj (encode (i,a))
  exact ⟨t,ht,by rw [cut,eq,decode_encode (show Mixed.Legal (i,a) from h)]⟩

private theorem high_bit (n : Nat) (bits : Fin (n+1) → Bool) :
    (mask bits).val = (mask (fun i : Fin n => bits i.castSucc)).val +
      2^n * (if bits (Fin.last n) then 1 else 0) := by
  induction n with
  | zero => simp [mask,show Fin.last 0 = 0 from rfl]
  | succ n ih =>
    have lower := ih (fun i => bits i.succ)
    simp only [Fin.succ_castSucc,Fin.succ_last] at lower
    change (mask (fun i : Fin (n+1) => bits i.succ)).val * 2 + (if bits 0 then 1 else 0) =
      (mask (fun i : Fin n => bits i.succ.castSucc)).val * 2 + (if bits 0 then 1 else 0) + _
    rw [lower,Nat.pow_succ,Nat.mul_right_comm (2^n)]
    rw [Nat.add_mul]
    ac_rfl

def classValue (n t j : Nat) : Nat :=
  (mask (fun i => decide ((digits n t i).val = j))).val

theorem left_value (n t : Nat) : (cut n t).2.val = classValue n t 0 := by
  simp only [cut,Covering.decode,Fin.ext_iff,classValue,Fin.val_zero]

theorem right_value (n t : Nat) :
    (other (cut n t).1 (cut n t).2).val = classValue n t 1 := by
  rw [cut,other_decode]
  simp only [Fin.ext_iff,classValue,Fin.val_one]

def tritFlag (t j : Nat) : Nat := if t%3 = j then 1 else 0

/-- Each pass appends one binary digit to each class accumulator. -/
theorem classValue_step (n t j a : Nat) :
    2^(n+1)*a + classValue (n+1) t j =
      2^n*(2*a + tritFlag t j) + classValue n (t/3) j := by
  unfold classValue
  rw [high_bit n]
  simp only [digits_cast,digits_last,decide_eq_true_eq,tritFlag]
  rw [Nat.pow_succ,Nat.mul_add,← Nat.mul_assoc]
  omega

end MSSC.RAM.Flow.Walk
