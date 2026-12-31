import MSSC.PackTapeFinishFlags

/-! Layout of the final refinement records in the logical heap. A
partly written table preserves every old minimum and both input arrays,
including the scaled arrays used by later flag reads. -/
namespace MSSC.Edition2.Tape.EndPass
open RAM RAM.Flow
noncomputable section

variable {g : Nat} (x : Tape g)

def start := recordAddr x.n 0 - x.off
def length := 3 * 2^x.n

def word (j : Nat) : Int :=
  if h : j/3 < 2^x.n then
    let i : Index x.n := ⟨j/3,h⟩
    if j%3 = 0 then x.m (recordAddr x.n i.val)
    else if j%3 = 1 then x.flag i 0 else x.flag i 1
  else 0

def partialRows (d : Mem) (k : Nat) := region d (start x) k (word x)

theorem at_index (i : Index x.n) (u : Nat) :
    recordAddr x.n i.val + u - x.off = start x + (3*i.val+u) := by
  have := x.small
  unfold start recordAddr
  omega

theorem start_le (ge : 5 ≤ g) : 80 ≤ start x := by
  have bound : 32 ≤ 2^x.n := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_trans ge x.large)
  have := x.small
  unfold start recordAddr
  omega

theorem end_le : x.off + (start x + length x) ≤ 128 * 2^x.n := by
  have := x.small
  have := Nat.two_pow_pos x.n
  unfold start length recordAddr
  omega

theorem below : start x + length x ≤ x.base 0 := by
  have := end_le x
  have := x.high 0
  omega

theorem at_minimum (i : Index x.n) : word x (3*i.val) = x.m (recordAddr x.n i.val) := by
  simp only [word,show 3*i.val/3 = i.val by omega,show 3*i.val%3 = 0 by omega,
    dite_eq_left i.isLt,ite_true]

theorem at_zero (i : Index x.n) : word x (3*i.val+1) = x.flag i 0 := by
  simp only [word,show (3*i.val+1)/3 = i.val by omega,show (3*i.val+1)%3 = 1 by omega,
    dite_eq_left i.isLt,show ¬ (1:Nat) = 0 by decide,ite_false,ite_true]

theorem at_one (i : Index x.n) : word x (3*i.val+2) = x.flag i 1 := by
  simp only [word,show (3*i.val+2)/3 = i.val by omega,show (3*i.val+2)%3 = 2 by omega,
    dite_eq_left i.isLt,show ¬ (2:Nat) = 0 by decide,show ¬ (2:Nat) = 1 by decide,ite_false]

variable {d : Mem} {k : Nat}

theorem above (limit : k ≤ length x) {j : Nat} (hi : x.base 0 ≤ j) :
    partialRows x d k j = d j := by
  have := below x
  exact ite_eq_right (by omega)

variable (ge : 5 ≤ g) (frame : ∀ j, 80 ≤ j → j < x.base 0 → d j = x.data j)
include ge frame

theorem kept_minimum (i : Index x.n) :
    partialRows x d k (recordAddr x.n i.val-x.off) = x.m (recordAddr x.n i.val) := by
  have a := start_le x ge
  have b := below x
  have pos : 3*i.val < length x := by have := i.isLt; unfold length; omega
  have eq : recordAddr x.n i.val-x.off = start x + 3*i.val := at_index x i 0
  rw [eq]
  by_cases lt : 3*i.val < k
  · rw [partialRows,region_at _ _ _ lt,at_minimum]
  · rw [partialRows,region,ite_eq_right (by omega),frame _ (by omega) (by omega),data]
    have := x.small
    exact congrArg x.m (by unfold recordAddr at *; omega)

theorem kept_arrays (limit : k ≤ length x) (j : Nat)
    (lo : 128*2^x.n ≤ j) (hi : j < 132*2^x.n) :
    partialRows x d k (j-x.off) = x.m j := by
  have := start_le x ge
  have := end_le x
  have := x.small
  have := x.high 0
  rw [partialRows,region,ite_eq_right (by omega),frame _ (by omega) (by omega),
    data,Nat.add_sub_of_le (by omega)]

end
end MSSC.Edition2.Tape.EndPass
