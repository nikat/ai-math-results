import MSSC.ChooseFetch
import MSSC.ChooseMass
import MSSC.ChooseSplit

/-! Invariant of the inner fixed-weight subset decoder. At every
step the rank lies in the interval of the remaining completions. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n a b r h q C S v w i j N : Nat} {m t : Mem}
  {xs ys : List Nat}

structure Cursor (m : Mem) (a r h q v : Nat) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  left : m 11 = r
  need : m 12 = h
  count : m 13 = ways r h
  rank : m 14 = q
  ptr : m 17 = a
  acc : m 18 = v

def Tape (m : Mem) (a : Nat) : List Nat → Prop
  | [] => True
  | w :: ws => m a = w ∧ Tape m (a+1) ws

theorem tape_congr (read : Tape m a xs)
    (same : ∀ j, a ≤ j → j < a+xs.length → t j = m j) : Tape t a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons e xs ih =>
    rw [List.length_cons] at same
    exact ⟨(same a (by omega) (by omega)).trans read.1,
      ih read.2 (fun j lo hi => same j (by omega) (by omega))⟩

def Preserve (m t : Mem) := ∀ j, j < 11 ∨ 19 < j → t j = m j

theorem Preserve.trans {u : Mem} (h : Preserve m u) (k : Preserve u t) :
    Preserve m t := fun j hj => (k j hj).trans (h j hj)

def startStep := Cmd.seq fetch split

structure Before (m : Mem) (a r h q v w : Nat) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  left : m 11 = r
  need : m 12 = h
  count : m 13 = ways (r+1) h
  rank : m 14 = q
  skip : m 15 = ways r h
  test : m 16 = ↑(q+1 : Nat) - (ways r h : Int)
  ptr : m 17 = ↑(a+1 : Nat)
  acc : m 18 = v
  item : m 19 = w

theorem startStep_eval (state : Cursor m a (r+1) h q v) (src : m a = w)
    (lt : q < ways (r+1) h) (size : r+1 ≤ n) (fit : w ≤ 2^n) (bits : 2*n+4 ≤ W)
    (lo : 80 ≤ a) (last : Addr H W (a+1)) :
    ∃ t, Eval H W startStep m t 8 ∧ Before t a r h q v w ∧ Preserve m t := by
  have wt : Data W (w : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=n) (by simpa using fit)) (by omega)
  obtain ⟨s,ev,item,ptr,fr⟩ := fetch_eval state.ptr state.one src lo last wt
  have cap := Nat.le_trans (ways_le (r+1) h) (Nat.pow_le_pow_right (by decide) size)
  have ctr : r+1 ≤ 2^n := Nat.le_trans size (Nat.le_of_lt Nat.lt_two_pow_self)
  have same (j : Nat) (hj : j < 17 ∨ j = 18 ∨ 19 < j) := fr j (by omega) (by omega)
  obtain ⟨t,run,left,diff,rem,save⟩ := split_eval
    ((same _ (by decide)).trans state.left) ((same _ (by decide)).trans state.need)
    ((same _ (by decide)).trans state.count) ((same _ (by decide)).trans state.rank)
    ((same _ (by decide)).trans state.one) ((ways_pos _ _).mp (by omega)) lt cap ctr bits
    (last.down (by omega))
  rw [skip_div] at left diff
  have keep (j : Nat) (hj : j < 11 ∨ 11 < j ∧ j < 15 ∨ j = 18 ∨ 19 < j) :=
    (save j (by omega) (by omega) (by omega)).trans (same j (by omega))
  exact ⟨_,ev.seq run,⟨(keep _ (by decide)).trans state.zero,(keep _ (by decide)).trans state.one,
    rem,(keep _ (by decide)).trans state.need,(keep _ (by decide)).trans state.count,
    (keep _ (by decide)).trans state.rank,left,diff,
    (save _ (by decide) (by decide) (by decide)).trans ptr,(keep _ (by decide)).trans state.acc,
    (save _ (by decide) (by decide) (by decide)).trans item⟩,fun j hj => keep j (by omega)⟩

end MSSC.RAM.Flow.QuotaK
