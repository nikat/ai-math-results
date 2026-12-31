import MSSC.PackReported
import MSSC.ChooseMass

/-! The zero shift produces an ordinary disjoint pair. Count such
pairs with two binary quotas, independently of any mask score. -/
namespace MSSC.Edition2.Binary.Site
open Mask Covering.Quota

theorem weight_mass (m i : Nat) :
    addressSum m (fun X => if weight X == i then (1:Int) else 0) = ways m i := by
  induction m generalizing i with
  | zero => cases i <;> rfl
  | succ m ih =>
    have no (j : Nat) : (j+1 == 0) = false := by simp
    have yes (i j : Nat) : (i+1 == j+1) = (i == j) := by simp
    cases i with
    | zero =>
      rw [addressSum]
      simp only [no,weight_cons,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,
        Bool.false_eq_true,↓reduceIte,Suffix.sum_zero,Int.add_zero,ih,ways_nil]
    | succ i =>
      rw [addressSum]
      simp only [weight_cons,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,
        yes,ih,ways_succ,Int.natCast_add]

def disjoint {m : Nat} (X Y : Addr m) :=
  prod (check distinct) (zeroAddr m) X Y == 1

def partner {m : Nat} (X : Addr m) (l : Nat) (Y : Addr m) :=
  if disjoint X Y && weight Y == l then (1:Int) else 0

theorem partner_mass {m : Nat} (X : Addr m) (l : Nat) :
    addressSum m (partner X l) = ways (m-weight X) l := by
  induction X generalizing l with
  | nil => cases l <;> rfl
  | @cons m b X ih =>
    have size := weight_le X
    rw [addressSum,weight_cons]
    have f (b : Bool) (Y : Addr m) :
        partner (.cons b X) l (.cons false Y) = partner X l Y := by
      cases b <;> simp [partner,disjoint,weight_cons,zeroAddr,prod,check,distinct]
    simp only [f,ih]
    cases b with
    | true =>
      have u (Y : Addr m) : partner (.cons true X) l (.cons true Y) = 0 := by
        simp [partner,disjoint,zeroAddr,prod,check,distinct]
      simp only [u,Suffix.sum_zero,Bool.toNat_true,Nat.add_sub_add_right,Int.add_zero]
    | false =>
      simp only [Bool.toNat_false,Nat.add_zero,show m+1-weight X = m-weight X+1 by omega]
      cases l with
      | zero =>
        have u (Y : Addr m) : partner (.cons false X) 0 (.cons true Y) = 0 := by
          simp [partner,weight_cons]
        simp only [u,Suffix.sum_zero,ways_nil,Int.add_zero]
      | succ l =>
        have u (Y : Addr m) : partner (.cons false X) (l+1) (.cons true Y) = partner X l Y := by
          simp [partner,disjoint,weight_cons,zeroAddr,prod,check,distinct]
        simp only [u,ih,ways_succ,Int.natCast_add]

def legal {m : Nat} (i l : Nat) (X Y : Addr m) :=
  disjoint X Y && weight X == i && weight Y == l

theorem legal_mass (i j l : Nat) :
    pairs (n:=i+j+l) (legal i l) = ↑(ways (i+j+l) i * ways (j+l) l : Nat) := by
  have sum (X : Addr (i+j+l)) :
      addressSum (i+j+l) (fun Y => if legal i l X Y then (1:Int) else 0) =
      (if weight X == i then (1:Int) else 0)*↑(ways (j+l) l) := by
    by_cases eq : weight X = i
    · simp only [legal,eq,beq_self_eq_true,Bool.and_true,↓reduceIte,Int.one_mul]
      have h := partner_mass X l
      rw [eq,show i+j+l-i=j+l by omega] at h
      exact h
    · simp [legal,eq,Suffix.sum_zero]
  rw [pairs]
  simp only [sum,Suffix.sum_right,weight_mass,Int.natCast_mul]

end MSSC.Edition2.Binary.Site
