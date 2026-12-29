import HeapBounds.Winner
import HeapBounds.Counts

/-!
# Integer checks for grouped shuffles

For a winning seven the maximum occupies rank 13. Its remaining six
positions form a subset of ranks 0 through 12. The other seven occupies
the complement. The sum of the j-th smallest selected rank, starting
with j = 0, can be evaluated by separating the choices above and below it.
-/
namespace HeapBounds.Seven.Path

def positionSum (j : ℕ) : ℕ :=
  ((List.range 13).map fun r => r * r.choose j * (12-r).choose (5-j)).sum

def positions (j : ℕ) : ℕ :=
  ((List.range 13).map fun r => r.choose j * (12-r).choose (5-j)).sum

theorem positions_check :
    (List.range 6).map positions = [1716,1716,1716,1716,1716,1716] ∧
    (List.range 6).map positionSum = [1716,5148,8580,12012,15444,18876] := by
  decide +kernel

abbrev Profile := List ((ℕ × ℕ) × (ℕ × ℕ))

def pair (t : Profile) (m : ℕ) := t[m]?.getD ((0,0),(0,0))

def n (t : Profile) (m : ℕ) := (pair t m).1.1 + (pair t m).2.1

/-- If B,C are the old ranks of the triple root and its larger leaf,
the four insertion counts are 1, 13-B, B-C, C+1. B has mean 11.
For a leaf of local rank j, the mean of C is 2*j+1. The second component
of each profile cell is the sum of j over the indicated sevens. -/
def slotCount (t : Profile) (m : ℕ) (first : Bool) (e : ℕ) : ℕ :=
  let (s,u) := if first then (pair t m).2 else (pair t m).1
  match e with
  | 0 => s
  | 1 => 2*s
  | 2 => 10*s - 2*u
  | _ => 2*u + 2*s

def dir (m : ℕ) (first : Bool) := if m < 4 then 1 else if first then 2 else 0

def observed (t : Profile) (a b : ℕ) (left first : Bool) (e : ℕ) : ℕ :=
  let m := if left then a else b
  let l := if left then b else a
  n t l * 1716 * slotCount t m first e

def predicted (t : Profile) (a b : ℕ) (left first : Bool) (e : ℕ) : ℕ :=
  n t a * n t b * 2 * 1716 * 15 * dir (if left then a else b) first * 2^e

def tests (t : Profile) : Bool :=
  (List.range 8).all fun a => (List.range 8).all fun b =>
    [false,true].all fun l => [false,true].all fun f => (List.range 4).all fun e =>
      60 * observed t a b l f e == predicted t a b l f e

set_option maxHeartbeats 10000000 in
theorem all_checks : tests table = true := by
  rw [moments_table]
  decide +kernel

theorem checked {a b e : ℕ} (ha : a < 8) (hb : b < 8) (l f : Bool) (he : e < 4) :
    60 * observed table a b l f e = predicted table a b l f e := by
  have eq := all_checks
  simp only [tests,List.all_eq_true,List.mem_range,beq_iff_eq] at eq
  exact eq a ha b hb l (by cases l <;> simp) f (by cases f <;> simp) e he

end HeapBounds.Seven.Path

namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
open HeapBounds.Seven.Path
open scoped Classical
noncomputable section

def encodeFlags (m : Marks) :=
  4 * m.directed.toNat + 2 * m.fst.toNat + m.snd.toNat

def encodeRise : Rise → ℕ
  | .seven => 0
  | .three => 1
  | .leaf => 2
  | .none => 3

theorem flag_bound (m : Marks) : encodeFlags m < 8 := by
  rcases m with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- The remaining combinatorial step is identifying the integer sums
over the original fifteen ranks with the grouped counts. -/
structure Grouping : Prop where
  actual : ∀ v : View, (∑ q, if view q = v then 1 else 0 : ℕ) =
    observed table (encodeFlags v.1) (encodeFlags v.2.1)
      v.2.2.left v.2.2.first (encodeRise v.2.2.rise)
  law : ∀ v : View, (∑ q, expected v (view q).1 (view q).2.1) =
    predicted table (encodeFlags v.1) (encodeFlags v.2.1)
      v.2.2.left v.2.2.first (encodeRise v.2.2.rise)

theorem Grouping.counts (h : Grouping) : Counts := by
  intro v
  rw [h.actual,h.law]
  exact checked (flag_bound _) (flag_bound _) _ _ (by cases v.2.2.rise <;> decide)

def Grouping.ready (h : Grouping) : Ready :=
  completeReady (fresh_of_counts h.counts)

end
end HeapBounds.Inventory.Lower.Fifteen.Allocation

#print axioms HeapBounds.Seven.Path.positions_check
#print axioms HeapBounds.Seven.Path.all_checks
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.Grouping.ready
