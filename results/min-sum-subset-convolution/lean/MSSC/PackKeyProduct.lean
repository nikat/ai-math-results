import MSSC.PackQueryTotals

/-! Factor a sum over a tuple of independent key digits.
The empty alphabet and the empty tuple are both allowed. -/
namespace MSSC.Edition2.Dense
open Kron Pack

variable {n p : Nat}

private theorem cast_list (xs : List Nat) :
    (xs.map (fun x : Nat => (x:Int))).sum = (xs.sum : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,List.sum_cons,ih,List.sum_cons,Int.natCast_add]

theorem total_ofFn (f : Fin n → Nat) :
    (total n fun i => ↑(f i)) = (↑(List.ofFn f).sum:Int) := by
  have h : (List.finRange n).map f = List.ofFn f := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  rw [← h,← cast_list,List.map_map]
  rfl

theorem sum_nsum (n : Nat) (f : Nat → Nat) :
    (List.ofFn (fun k : Fin n => f k.val)).sum = nsum f n := by
  have eq : List.ofFn (fun k : Fin n => f k.val) = (List.range n).map f := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  rw [eq]
  clear eq
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih];simp [nsum]

theorem total_nsum (n : Nat) (f : Nat → Nat) :
    (total n fun k => ↑(f k.val)) = (↑(nsum f n):Int) := by
  rw [total_ofFn (fun k : Fin n => f k.val),sum_nsum]

private theorem head_digit (x : Fin (p^n)) (y : Fin p) :
    Little.digits (n:=n+1) (p:=p) (pairFin x y) 0 = y := by
  apply Fin.ext
  rw [Little.digit (p:=p) (n:=n+1) (pairFin x y) 0,Fin.val_zero,Nat.pow_zero,Nat.div_one]
  exact congrArg Fin.val (rightFin_pairFin x y)

private theorem tail_digit (x : Fin (p^n)) (y : Fin p) (j : Fin n) :
    Little.digits (n:=n+1) (p:=p) (pairFin x y) j.succ = Little.digits x j := by
  apply Fin.ext
  rw [Little.digit (p:=p) (n:=n+1) (pairFin x y) j.succ,Little.digit,Fin.val_succ,
    @Nat.pow_succ' p j.val,← Nat.div_div_eq_div_mul]
  exact congrArg (fun z : Fin (p^n) => z.val/p^j.val%p) (leftFin_pairFin x y)

theorem total_product (f : Fin n → Fin p → Nat) :
    (total (p^n) fun k => ↑((List.ofFn (fun i => f i (Little.digits k i))).prod)) =
      (↑((List.ofFn (fun i => (List.ofFn (f i)).sum)).prod):Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let g := fun i : Fin n => f i.succ
    let v := fun k : Fin (p^n) => (List.ofFn fun i => g i (Little.digits k i)).prod
    let F := fun k : Fin (p^(n+1)) => (↑((List.ofFn (fun i => f i (Little.digits k i))).prod):Int)
    have at_pair (x : Fin (p^n)) (y : Fin p) :
        F (pairFin x y) = (f 0 y : Int) * v x := by
      simp only [F,List.ofFn_succ,List.prod_cons,head_digit,tail_digit,Int.natCast_mul]
      rfl
    refine (total_pair (p^n) p F).trans ?_
    have row (x : Fin (p^n)) :
        (total p fun y => F (pairFin x y)) = (↑(List.ofFn (f 0)).sum:Int) * v x := by
      refine (total_congr (at_pair x)).trans ?_
      rw [← total_ofFn]
      exact accum_mul _ _ _
    refine (total_congr row).trans ?_
    rw [List.ofFn_succ,List.prod_cons,Int.natCast_mul,← ih g]
    exact mul_accum _ _ _

end MSSC.Edition2.Dense
