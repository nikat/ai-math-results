import MSSC.PackBankProgram
import MSSC.PackFiniteRead

/-! Grouping consecutive digits and pairing with an empty suffix
do not change the index. Padding appends a fixed run of digits. -/
namespace MSSC.Edition2.Sparse
open Kron RAM.Flow.FuseK

variable {p m d k : Nat}

theorem next (x : Word p (m+1)) :
    (index x).val = p*(index (fun i : Fin m => x i.castSucc)).val + (x (Fin.last m)).val :=
  rfl

theorem join (m d : Nat) (x : Word p (m+d)) :
    (index x).val = p^d*(index (fun i : Fin m => x (i.castAdd d))).val +
      (index (fun i : Fin d => x (i.natAdd m))).val := by
  induction d with
  | zero => simp [index]
  | succ d ih =>
    erw [next,next (fun i : Fin (d+1) => x (i.natAdd m)),ih (fun j => x j.castSucc),
      Nat.mul_add,←Nat.mul_assoc,Nat.pow_succ',Nat.add_assoc]
    rfl

theorem group_value (x : Word p (k*d)) :
    (index (Kron.group (k:=k) (d:=d) x)).val = (index x).val := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [next,join (k*d) k x]
    simp only [Kron.group,Kron.pack_castSucc,Kron.pack_last]
    rw [← ih (fun i => x (i.castAdd k))]
    rfl

theorem pair_value (x : Word p m) :
    (index (paired x (Suffix.empty m))).val = (index x).val := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [next,next x,show (fun i : Fin m => paired x (Suffix.empty (m+1)) i.castSucc) =
      paired (fun i : Fin m => x i.castSucc) (Suffix.empty m) from rfl,ih]
    simp only [paired,pairFin,Suffix.empty,Nat.pow_zero,Nat.mul_one,Nat.add_zero]

theorem pad_value {n : Nat} (h : m ≤ n) (a : Fin p) (x : Word p m) :
    (index (Kron.pad h a x)).val = p^(n-m)*(index x).val +
      (index (fun _ : Fin (n-m) => a)).val := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [join m q,Nat.add_sub_cancel_left]
  simp only [Kron.pad,Fin.val_castAdd,Fin.val_natAdd,dite_eq_left (Fin.isLt _),
    dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]

def slot (h : 0 < k) (a : Fin p) (x : Word p m) :=
  (index (paired (packWord h a x) (Suffix.empty (m/k+1)))).val

theorem slot_value (h : 0 < k) (a : Fin p) (x : Word p m) :
    slot h a x = p^(k*(m/k+1)-m)*(index x).val +
      (index (fun _ : Fin (k*(m/k+1)-m) => a)).val := by
  rw [slot,pair_value,packWord,group_value,pad_value]

end MSSC.Edition2.Sparse
