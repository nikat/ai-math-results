import MSSC.SuffixBatch

/-!
Materialize a value and its arithmetic work count together. The
callback runs once per address or list occurrence. The counters
include only the work charged by the callback.
-/
namespace MSSC.Kron
open Mask Suffix
variable {α β : Type}

def build : (n : Nat) → (Addr n → α × Nat) → ArrayTree α n × Nat
  | 0, f =>
    let v := f .nil
    (.leaf v.1,v.2)
  | n+1, f =>
    let lo := build n (fun s => f (.cons false s))
    let hi := build n (fun s => f (.cons true s))
    (.fork lo.1 hi.1,lo.2+hi.2)

theorem build_read (n : Nat) (f : Addr n → α × Nat) (s : Addr n) :
    (build n f).1.read s = (f s).1 := by
  induction n with
  | zero => cases s; rfl
  | succ n ih =>
    cases s with
    | cons b s => cases b <;> exact ih _ _

theorem build_cost (n : Nat) (f : Addr n → α × Nat) (k : Nat) (h : ∀ s, (f s).2 = k) :
    (build n f).2 = 2^n*k := by
  induction n with
  | zero => simpa [build] using h .nil
  | succ n ih =>
    simp only [build]
    rw [ih _ (fun s => h (.cons false s)),ih _ (fun s => h (.cons true s)),
      Nat.pow_succ,Nat.mul_two,Nat.add_mul]

def collect : List α → (α → β × Nat) → List β × Nat
  | [], _ => ([],0)
  | x::xs, f =>
    let head := f x
    let tail := collect xs f
    (head.1::tail.1,head.2+tail.2)

theorem collect_value (xs : List α) (f : α → β × Nat) :
    (collect xs f).1 = xs.map (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [collect,ih,List.map_cons]

theorem collect_cost (xs : List α) (f : α → β × Nat) (k : Nat) (h : ∀ x, (f x).2 = k) :
    (collect xs f).2 = xs.length*k := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    simp only [collect,h,ih,List.length_cons,Nat.succ_mul]
    exact Nat.add_comm _ _

end MSSC.Kron
