import MSSC.FloorFilterEvent

/-! Classify moving occurrences by their last changed position. Finish
that entire tag before proceeding to the next position. Previously
paid classes are insensitive to every later decision. -/

namespace MSSC.FloorFilter.Tags
open MSSC.Filter MSSC.Select

def cohort (xs : List Event) (v : Nat) := xs.filter (fun e => e.last == v)
def earlier (xs : List Event) (v : Nat) := xs.filter (fun e => decide (e.last < v))

theorem split_sum (xs : List Event) (v : Nat) (a : Event → Nat) :
    ((earlier xs (v+1)).map a).sum =
      ((earlier xs v).map a).sum + ((cohort xs v).map a).sum := by
  unfold earlier cohort
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rcases Nat.lt_trichotomy e.last v with h|h|h
    · simp only [List.filter_cons,decide_eq_true_eq,beq_iff_eq,h,
        show e.last < v+1 by omega,show ¬e.last=v by omega,↓reduceIte,List.map_cons,List.sum_cons]
      omega
    · simp only [List.filter_cons,decide_eq_true_eq,beq_iff_eq,h,Nat.lt_irrefl,
        Nat.lt_succ_self,↓reduceIte,List.map_cons,List.sum_cons]
      omega
    · simp only [List.filter_cons,decide_eq_true_eq,beq_iff_eq,
        show ¬ e.last < v+1 by omega,show ¬ e.last < v by omega,
        show ¬e.last=v by omega,↓reduceIte]
      exact ih

theorem split_length (xs : List Event) (v : Nat) :
    (earlier xs (v+1)).length = (earlier xs v).length + (cohort xs v).length := by
  have h (w : List Event) : (w.map (fun _ => 1 : Event → Nat)).sum = w.length := by
    induction w with
    | nil => rfl
    | cons a w ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_comm]
  simpa only [h] using split_sum xs v (fun _ => 1)

theorem prev_pay (xs : List Event) (os : List Nat) (g : Table) (v a m : Nat) :
    pay (earlier xs v) os (put g v a) m = pay (earlier xs v) os g m := by
  unfold pay
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  rw [e.earlier (of_decide_eq_true (List.mem_filter.mp he).2)]

theorem score_pay (xs : List Event) (os : List Nat) (g : Table) (v a m : Nat) :
    pay (cohort xs v) os (put g v a) m = score (cohort xs v) os g m a := by
  unfold pay score
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  rw [e.put_eq (eq_of_beq (List.mem_filter.mp he).2)]
  rfl

def next (xs : List Event) (os : List Nat) (k v : Nat) (g : Table) :=
  choose (score (cohort xs v) os g) k

theorem next_price (xs : List Event) (os : List Nat) (g : Table) (v k : Nat) :
    2^k * pay (cohort xs v) os (put g v (next xs os k v g)) (2^k) ≤
      (cohort xs v).length * os.length := by
  have t := choose_price (targets (cohort xs v) os g (2^k)) k
  rw [length_targets] at t
  rw [score_pay,next,same_choice,score_eq _ _ _ (Nat.two_pow_pos k) (choose_lt ..)
    (Nat.dvd_refl _)]
  exact t

/-- Complete all bits of one position before moving to the next. -/
def assign (xs : List Event) (os : List Nat) (k : Nat) : Nat → Table
  | 0 => fun _ => 0
  | v+1 =>
    let g := assign xs os k v
    put g v (next xs os k v g)

theorem assign_lt (xs : List Event) (os : List Nat) (k v i : Nat) :
    assign xs os k v i < 2^k := by
  induction v with
  | zero => exact Nat.two_pow_pos _
  | succ v ih =>
    rw [assign]
    dsimp only [put]
    split
    · exact choose_lt ..
    exact ih

theorem prefix_price (xs : List Event) (os : List Nat) (k v : Nat) :
    2^k * pay (earlier xs v) os (assign xs os k v) (2^k) ≤
      (earlier xs v).length * os.length := by
  induction v with
  | zero =>
    have a : earlier xs 0 = [] := List.filter_eq_nil_iff.mpr (by simp)
    simp [pay,a]
  | succ v ih =>
    rw [assign]
    dsimp only
    have e (g : Table) :
        pay (earlier xs (v+1)) os g (2^k) =
          pay (earlier xs v) os g (2^k) + pay (cohort xs v) os g (2^k) :=
      split_sum xs v _
    rw [e,prev_pay,Nat.mul_add,split_length,Nat.add_mul]
    exact Nat.add_le_add ih (next_price ..)

theorem assign_price (xs : List Event) (os : List Nat) (k n : Nat)
    (h : ∀ e ∈ xs, e.last < n) :
    2^k * pay xs os (assign xs os k n) (2^k) ≤ xs.length * os.length := by
  have t := prefix_price xs os k n
  rw [show earlier xs n = xs by
    exact List.filter_eq_self.mpr fun e he => decide_eq_true (h e he)] at t
  exact t

end MSSC.FloorFilter.Tags
