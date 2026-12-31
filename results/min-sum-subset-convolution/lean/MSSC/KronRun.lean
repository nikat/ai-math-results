import MSSC.KronGrid
import MSSC.KronSums
import MSSC.KronStorage
import MSSC.KronWidth

/-! Relate the slice algorithm to the full Kronecker matrix and count
its operations. The transpose is another rectangular instance. -/
namespace MSSC.Kron
open Tensor
variable {p q n : Nat}

theorem read_snoc (v : Vector (Grid p n) p) (a : Fin p) (w : Word p n) :
    read p (n+1) v (snoc w a) = read p n v[a.val] w := by
  simp only [read,snoc_last,snoc_cast]

theorem entry_snoc (M : Matrix p q) (y : Word q (n+1)) (x : Word p n) (a : Fin p) :
    entry M y (snoc x a) =
      entry M (fun i : Fin n => y i.castSucc) x * M (y (Fin.last n)) a := by
  simp only [entry,product,snoc_last,snoc_cast]

theorem act_succ (M : Matrix p q) (f : Word p (n+1) → Int) (y : Word q (n+1)) :
    act M f y = sigma p (fun a =>
      act M (fun x : Word p n => f (snoc x a)) (fun j => y j.castSucc) * M (y (Fin.last n)) a) := by
  unfold act
  rw [sum]
  apply congrArg (sigma p)
  funext a
  rw [← sum_right]
  apply congrArg (sum p n)
  funext x
  rw [entry_snoc,Int.mul_assoc]

theorem run_correct (M : Matrix p q) (n : Nat) (v : Grid p n) (y : Word q n) :
    read q n (run M n v).1 y = act M (read p n v) y := by
  induction n with
  | zero =>
    exact (Int.mul_one v).symm
  | succ n ih =>
    rw [run]
    dsimp only
    rw [read_fill,inner_value,act_succ]
    apply congrArg (sigma p)
    funext a
    simp only [Vector.getElem_ofFn,ih]
    change act M (read p n _) _ * _ = act M (fun z => read p (n+1) v (snoc z a)) _ * _
    have e : (fun z => read p (n+1) v (snoc z a)) =
        read p n (show Vector (Grid p n) p from v)[a.val] :=
      funext (read_snoc v a)
    rw [e]

theorem run_cost (M : Matrix p q) (n : Nat) (v : Grid p n) :
    (run M n v).2 = work p q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,work]
    dsimp only
    congr 1
    · apply tally_const
      intro i
      rw [Vector.getElem_ofFn,ih]
    · rw [Nat.mul_comm]
      exact fill_cost _ _ _ _ (fun _ => inner_cost ..)

theorem run_bound {H : Nat} (hp : p ≤ H) (hq : q ≤ H)
    (M : Matrix p q) (n : Nat) (v : Grid p n) :
    (run M n v).2 ≤ 2*n*p*H^n := by
  rw [run_cost]
  exact work_bound hp hq n

theorem run_width (M : Matrix p q) (n : Nat) (v : Grid p n) (k w : Nat)
    (hp : p ≤ 2^k) (hc : ∀ i j, (M i j).natAbs ≤ 2^k)
    (hv : ∀ a, (read p n v a).natAbs ≤ 2^w) (y : Word q n) :
    (read q n (run M n v).1 y).natAbs.log2 + 2 ≤ 2*k*n + w + 2 := by
  rw [run_correct]
  exact act_width _ _ k w hp hc hv _

end MSSC.Kron
