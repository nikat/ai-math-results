import MSSC.OrbitSolve
import MSSC.OrbitList
import MSSC.OrbitHeads

/-! Pick one outer word per coset of the restricted mask image and
compute the translating address from a requested target. -/
namespace MSSC.RAM.Flow.OrbitK
open Covering GridK MosaicK

variable {n : Nat} (F : Fin n → Bool) (D : MapSpec n) (J : Index n)

def active (j : Fin n) := F j && !bitsOf J j

def rows := reps (free (active F J) D.D)

def shiftFor (l : Join.Label n) := solve (active F J) D.D (bitsOf l.1)

theorem rows_count :
    (rows F D J).length * 2^D.bits =
      2^wt (active F J) * D.kernel (mask fun j => !active F J j) := by
  rw [rows,reps_length,free_count _ D.D D.linear,kernel_spec]

theorem rows_nodup : (rows F D J).Nodup := reps_nodup _

theorem rows_outer (B : Index n) (mem : B ∈ rows F D J) : outerMask F B = B := by
  apply index_ext
  intro j
  change bitsOf (outerMask F B) j = bitsOf B j
  rw [outerMask_bit]
  cases bj : bitsOf B j with
  | false => exact Bool.and_false _
  | true =>
    have h := free_sub (active F J) D.D j ((mem_reps _ B).mp mem j bj)
    rw [((Bool.and_eq_true _ _).mp h).1]; rfl

variable (l : Join.Label n) (right : ∀ j, F j = true → bitsOf J j = bitsOf l.2 j)

include right in
theorem base_active (a : Mask.Addr D.bits) (j : Fin n) :
    bitsOf (base F D a l) j =
      (active F J j && Mask.addBit (D.D a j) (bitsOf l.1 j)) := by
  rw [base_bit,active,DonorK.pivotBit]
  cases e : F j with
  | false => rfl
  | true =>
    rw [right _ e]
    cases bitsOf l.2 j <;> simp [Mask.shiftBit]

include right in
theorem selected : base F D (shiftFor F D J l) l ∈ rows F D J := by
  apply (mem_reps _ _).mpr
  intro j hj
  rw [base_active F D J l right] at hj
  obtain ⟨hs,bit⟩ := (Bool.and_eq_true _ _).mp hj
  exact solve_correct _ _ D.linear _ j hs bit

private theorem same_bit (a b i : Bool) (h : Mask.addBit a i = false)
    (k : Mask.addBit b i = false) : Mask.addBit a b = false := by
  cases a <;> cases b <;> cases i <;> first | rfl | contradiction

include right in
theorem unique (a b : Mask.Addr D.bits)
    (ha : base F D a l ∈ rows F D J) (hb : base F D b l ∈ rows F D J) :
    base F D a l = base F D b l := by
  have zero (c : Mask.Addr D.bits) (hc : base F D c l ∈ rows F D J)
      (j : Fin n) (on : active F J j = true) (off : free (active F J) D.D j = false) :
      Mask.addBit (D.D c j) (bitsOf l.1 j) = false := by
    cases eq : Mask.addBit (D.D c j) (bitsOf l.1 j) with
    | false => rfl
    | true =>
      have bit := (base_active F D J l right c j).trans (by rw [on,eq]; rfl : _ = true)
      have eq' := (mem_reps _ _).mp hc j bit
      rw [off] at eq'
      contradiction
  have vanish := determined (active F J) D.D D.linear (Mask.translate a b) (by
    intro j on off
    rw [D.linear]
    exact same_bit _ _ _ (zero a ha j on off) (zero b hb j on off))
  apply index_ext
  intro j
  change bitsOf (base F D a l) j = bitsOf (base F D b l) j
  rw [base_active F D J l right,base_active F D J l right]
  cases h : active F J j with
  | false => rfl
  | true =>
    have eq := vanish j h
    rw [D.linear] at eq
    cases x : D.D a j <;> cases y : D.D b j <;> first | rfl | simp [x,y,Mask.addBit] at eq

end MSSC.RAM.Flow.OrbitK
