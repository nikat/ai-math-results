import MSSC.MosaicCode

/-! Applying the address mask a second time recovers the original
row label on the selected outer coordinates. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering DonorK GridK

variable {n : Nat} (F : Fin n → Bool) (D : MapSpec n) (J : Index n)
    (γ : Mask.Addr D.bits) (l : Join.Label n) (x : Head n D.bits)

def recover (a : Head n D.bits) :=
  mask (fun j => F j && Mask.shiftBit (bitsOf a.2 j) (bitsOf J j) (D.D a.1 j))

def base := mask (fun j => F j && pivotBit D γ l j)

theorem recover_bit (j : Fin n) :
    bitsOf (recover F D J x) j =
      (F j && Mask.shiftBit (bitsOf x.2 j) (bitsOf J j) (D.D x.1 j)) :=
  mask_bit _ _

theorem base_bit (j : Fin n) : bitsOf (base F D γ l) j = (F j && pivotBit D γ l j) :=
  mask_bit _ _

theorem recover_outer :
    recover F D J (x.1,outerMask F x.2) = recover F D J x := by
  apply index_ext
  intro j
  change bitsOf (recover F D J (x.1,outerMask F x.2)) j = bitsOf (recover F D J x) j
  simp only [recover_bit,outerMask_bit]
  cases F j <;> rfl

private theorem shift_iff (x y v m : Bool) :
    Mask.shiftBit x v m = y ↔ x = Mask.shiftBit y v m := by
  cases x <;> cases y <;> cases v <;> cases m <;> decide

theorem recover_iff (right : ∀ j, F j = true → bitsOf J j = bitsOf l.2 j) :
    recover F D J x = base F D γ l ↔
      ∀ j, F j = true → bitsOf x.2 j = pivotBit D (Mask.translate γ x.1) l j := by
  constructor
  · intro eq j hj
    have bit := congrArg (fun E => bitsOf E j) eq
    rw [recover_bit,base_bit,hj,Bool.true_and,Bool.true_and,right j hj,shift_iff] at bit
    rw [pivotBit_translate]
    exact bit
  · intro h
    apply index_ext
    intro j
    change bitsOf (recover F D J x) j = bitsOf (base F D γ l) j
    rw [recover_bit,base_bit]
    cases hj : F j with
    | false => rfl
    | true =>
      rw [Bool.true_and,Bool.true_and,right j hj,shift_iff,←pivotBit_translate]
      exact h j hj

theorem recovered (right : ∀ j, F j = true → bitsOf J j = bitsOf l.2 j) :
    recover F D J (x.1,outerMask F x.2) = base F D γ l ↔
      ∀ j, F j = true → bitsOf x.2 j = pivotBit D (Mask.translate γ x.1) l j := by
  rw [recover_outer,recover_iff F D J γ l x right]

theorem recovered_head (right : ∀ j, F j = true → bitsOf J j = bitsOf l.2 j)
    (outer : outerMask F x.2 = x.2) :
    recover F D J x = base F D γ l ↔
      ∀ j, F j = true → bitsOf x.2 j = pivotBit D (Mask.translate γ x.1) l j := by
  have eq := recovered F D J γ l x right
  rw [outer] at eq
  exact eq

end MSSC.RAM.Flow.MosaicK
