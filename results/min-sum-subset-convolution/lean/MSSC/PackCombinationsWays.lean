import MSSC.PackGaussRead
import MSSC.ChooseMass

/-! Compute a binomial count with one exact division per step.
The number of steps is at most the width, even at an invalid quota. -/
namespace MSSC.Edition2.Combinations
open Covering.Quota

variable {I : Type} {S : Scope I} {d a : I → Nat}

theorem read_ways (hd : Reads S d) (ha : Reads S a) (D : Poly S.n d) :
    Reads S (fun x => ways (d x) (a x)) := by
  let f := fun x j => ways (d x - a x + j) j
  let n := fun x => min (a x) (d x)
  have size : Poly S.n n := D.le fun _ => Nat.min_le_right ..
  have bound (x : I) (j : Nat) (hj : j < n x) : f x j < 2^(d x+1) := by
    unfold n at hj
    have len : d x-a x+j ≤ d x := by omega
    have lt := Nat.pow_le_pow_right (by decide : 0 < 2) len
    have h := Nat.le_trans (ways_le (d x-a x+j) j) lt
    unfold f
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos (d x)
    omega
  have val : Reads S (fun x => f x (n x)) := by
    apply Gauss.scanNat (d:=f) (ha.min hd) size (D.add (.const _ 1)) bound
    · exact (Reads.const S 1).congr fun x => (ways_nil _).symm
    intro J E p j ctx idx _ _ acc
    have mult := (((hd.sub ha).view ctx).add idx).add (.const _ 1)
    refine ((acc.mul mult).div (idx.add (.const _ 1))).congr ?_
    intro y
    dsimp only [f]
    rw [← take_mul_succ,Nat.mul_div_cancel _ (Nat.succ_pos _),Nat.add_assoc]
  refine (ha.ite_le hd val (.const S 0)).congr ?_
  intro x
  dsimp only [n,f]
  split
  · rename_i ok
    rw [Nat.min_eq_left ok,Nat.sub_add_cancel ok]
  · rename_i no
    exact ((ways_zero _ _).mpr (Nat.lt_of_not_ge no)).symm

end MSSC.Edition2.Combinations
