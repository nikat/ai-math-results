import MSSC.PackFold

/-! Powers and positional digit extraction. The radix can have
polynomial bit length. Only the exponent is required to be
polynomial as an integer. -/
namespace MSSC.Edition2
open RAM RAM.Flow
variable {I : Type} {S : Scope I} {k : I → Nat} {v : I → Int}

theorem Read.inFold (a : Read S v) (k : I → Nat) (d : I → Nat → Int) :
    Read (S.fold k d) (fun x => v x.1) :=
  ((a.pre Sigma.fst).bind _).bind _

theorem Read.power (a : Read S v) (count : Reads S k) (cap : Poly S.n k) :
    Read S (fun x => v x ^ k x) := by
  let d := fun x i => v x ^ i
  have init : Read S (fun x => d x 0) := by simpa [d] using Read.literal S 1
  apply Read.fold (d:=d) count cap init
  have small : Poly S.n (fun x => word (v x)) := a.short
  have size : Short (fun a : Cursor k => S.n a.1) (fun a => d a.1 a.2.val) := by
    apply short_of_power ((small.mul cap).pre (fun i : Cursor k => i.1))
    intro i
    have bits : Data (word (v i.1)) (v i.1) := Nat.le_refl _
    dsimp only [d]
    rw [Int.natAbs_pow,Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (size_of_data bits) _)
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_of_lt i.2.isLt))
  exact ((Read.acc (S:=S) (d:=d) size).mul (a.inFold k d)).congr
    fun i => (Int.pow_succ (v i.1) i.2.val).symm

theorem Reads.power {v : I → Nat} (a : Reads S v) (count : Reads S k)
    (cap : Poly S.n k) : Reads S (fun x => v x ^ k x) :=
  (Read.power a count cap).congr fun _ => (Int.natCast_pow ..).symm

theorem Reads.digit {v b : I → Nat} (a : Reads S v) (base : Reads S b)
    (count : Reads S k) (cap : Poly S.n k) :
    Reads S (fun x => (v x / b x ^ k x) % b x) :=
  (a.div (base.power count cap)).mod base

theorem Reads.bit {v : I → Nat} (a : Reads S v) (count : Reads S k) (cap : Poly S.n k) :
    Reads S (fun x => (v x / 2 ^ k x) % 2) := a.digit (.const _ 2) count cap

end MSSC.Edition2
