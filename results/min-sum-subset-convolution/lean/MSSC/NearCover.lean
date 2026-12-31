import MSSC.PeakOrders
import MSSC.OuterParts

/-!
Combine the global type bound with the two further covering steps.
The intermediate multinomials cancel. Only the last, fixed block
contributes a factor per copy in the resulting bound.
-/
namespace MSSC.Covering

theorem partCount_append (A B : Shape) :
    partCount (A ++ B) = partCount A * partCount B := by
  induction A with
  | nil => simp [partCount]
  | cons a A ih => rw [List.cons_append,partCount,ih,partCount,Nat.mul_assoc]

theorem fine_parts (B : Shape) (b : Nat) :
    partCount (fine B b) = (partCount B)^b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [fine,List.replicate_succ,List.flatten_cons,partCount_append,←fine,ih,
      Nat.pow_succ,Nat.mul_comm]

/-- Exact compatibility gain multiplied by the number of selected orders.
It suffices to apply the general split bound twice. -/
theorem mixed_ratio (B : Shape) (b n : Nat) (h : (fine B b).flatten.length ≤ n) :
    (mixedOrders B b).length * partCount (fine B b) ≤
      ((4*n+2)*(4*B.flatten.length+2)^b) * classCount (fine B b).flatten := by
  rw [fine_flat] at h
  have out := split_ratio (coarse B b) h
  rw [coarse_count] at out
  have localBound := Nat.pow_le_pow_left (split_ratio B (Nat.le_refl _)) b
  rw [Nat.mul_pow,Nat.mul_pow] at localBound
  rw [mixedOrders_length,fine_parts,Nat.mul_assoc, fine_flat]
  apply Nat.le_trans (Nat.mul_le_mul_left _ localBound)
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ out)
  exact Nat.le_of_eq (by ac_rfl)

def twoStage (U V : List Tint) (B : Shape) (b n : Nat)
    (h : n = (U::V::fine B b).flatten.length) : Family (U::V::fine B b) :=
  Family.refineLast (U:=U) (V:=V)
    (peakFamily (regions U V B b) n (by rw [regions_eq]; exact h)) (mixedFamily B b)

theorem twoStage_length (U V : List Tint) (B : Shape) (b n : Nat)
    (h : n = (U::V::fine B b).flatten.length) :
    (twoStage U V B b n h).orders.length =
      (peakOrders (regions U V B b) n).length * (mixedOrders B b).length :=
  Family.refineLast_length (U:=U) (V:=V)
    (peakFamily (regions U V B b) n (by rw [regions_eq]; exact h)) (mixedFamily B b)

def redundancy (n L b : Nat) : Nat :=
  2^globalLoss n * (4*n+2) * (4*L+2)^b

theorem twoStage_bound (U V : List Tint) (B : Shape) (b n : Nat)
    (h : n = (U::V::fine B b).flatten.length) :
    (twoStage U V B b n h).orders.length * partCount (U::V::fine B b) ≤
      redundancy n B.flatten.length b * classCount (U::V::fine B b).flatten := by
  have top := peakOrders_bound (t:=regions U V B b) (n:=n) (by rw [regions_eq]; exact h)
  unfold whole at top
  rw [regions_eq] at top
  have len : (fine B b).flatten.length ≤ n := by
    rw [h,List.flatten_cons,List.flatten_cons,List.length_append,List.length_append]
    omega
  have bot := mixed_ratio B b n len
  simp only [pieces,regions,tripleShape,partCount,Nat.mul_one] at top
  rw [twoStage_length,partCount,partCount,redundancy]
  let a := (peakOrders (regions U V B b) n).length * (classCount U * classCount V)
  have step := Nat.mul_le_mul_left a bot
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans step ?_)
  · unfold a; ac_rfl
  · have hh := Nat.mul_le_mul_left ((4*n+2)*(4*B.flatten.length+2)^b) top
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hh (Nat.le_of_eq ?_))
    · unfold a regions; ac_rfl
    · ac_rfl

end MSSC.Covering
