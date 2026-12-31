import MSSC.ProfileTapeBank
import MSSC.PackTapeResult

/-! Reduce the remaining input-width regime to the worker for
one sorted profile. This includes the real scaled data, the
register prelude and the physical count records. -/
namespace MSSC.Edition2.Profile.Fixed
noncomputable section
open Evidence

variable {D : Design} {c digit k g : ℕ} {F : Fixed D c digit}

theorem read_reserve (F : Fixed D c digit) : ReadSize F.reserve := by
  intro I S n read small
  exact (Reads.const _ 64).mul
    (((F.read_dispatchSpace read small).add ((Reads.const S 2).power read small)).add (.const _ 1))

private theorem pad (x : Tape g) : 256 ≤ (x.size+2)^8 :=
  Nat.pow_le_pow_left (by omega : 2 ≤ x.size + 2) 8

theorem tape_space (x : Tape g) :
    endAt F.reserve x ≤ (x.size+2)^8 * (F.dispatchSpace x.n + 2^x.n + 1) *
      2^(0*Rounds.h x.n) := by
  have len : tasks.length = 12 := rfl
  have le : x.base 0 ≤ 132*2^x.n := Nat.sub_le ..
  rw [Nat.zero_mul,Nat.pow_zero,Nat.mul_one]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (pad x))
  rw [endAt,len,startAt,reserve]
  omega

theorem tape_time (x : Tape g) :
    passTime (F.duration k) x ≤ (x.size+2)^8 * (F.dispatchTime k x.n + 2^x.n + 1) *
      2^(2*Rounds.h x.n) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (pad x)))
  rw [passTime,duration,Nat.mul_assoc,Nat.add_mul,Nat.add_mul]
  have := Nat.le_mul_of_pos_right (2^x.n) (Nat.two_pow_pos (2*Rounds.h x.n))
  omega

theorem Worker.middle (h : F.Worker k) (k0 : 128*rateUnit ≤ k) (d0 : 128*rateUnit ≤ digit) :
    Middle D := by
  let g := max 5 (F.base.height k ^ 2)
  obtain ⟨result,write,ok⟩ := Bank.pass (g:=g) (start:=F.base.height k ^ 2)
    (reserve:=F.reserve) (duration:=F.duration k) (Worker.bank h) F.read_reserve
    (Nat.le_max_left ..) (Nat.le_max_right ..)
  exact F.middle_of_dispatch k0 d0 (A:=2) (B:=0) (P:=8) (V:=fun _ => 2)
    write tape_time tape_space (Poly.const _ 2) ok

theorem Worker.bound (h : F.Worker k) (k0 : 128*rateUnit ≤ k) (d0 : 128*rateUnit ≤ digit) :
    Bound D :=
  bound_of_middle F.base.hd (h.middle k0 d0)

theorem claim_of_workers
    (run : ∀ {D : Design} (F : Fixed D 2 (128*rateUnit)), F.Worker (128*rateUnit)) :
    Claim := by
  intro A valid
  obtain ⟨F⟩ := fixed (digit:=128*rateUnit) (c:=2) valid (by decide) (by decide)
  exact Worker.bound (F:=F) (k:=128*rateUnit) (run F) (Nat.le_refl _) (Nat.le_refl _)

end
end MSSC.Edition2.Profile.Fixed
#print axioms MSSC.Edition2.Profile.Fixed.Worker.bound
#print axioms MSSC.Edition2.Profile.Fixed.claim_of_workers
