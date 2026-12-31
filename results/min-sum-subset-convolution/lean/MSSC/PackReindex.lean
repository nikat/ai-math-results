import MSSC.PackMaskOrder

/-! The same bit order serves the task permutation and all
letter permutations, with a polynomial RAM program for both
directions. -/
namespace MSSC.Edition2.Masks
open MSSC.Edition2.Suffix

def reorder (n : Nat) (f : Nat → Nat) (x : Nat) :=
  nsum (fun j => 2^j * cell x (f j)) n

theorem reorder_lt (n : Nat) (f : Nat → Nat) (x : Nat) : reorder n f x < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h : cell x (f n) < 2 := by have := binary x (f n);omega
    exact last ih h

theorem reorder_bit {n i : Nat} (f : Nat → Nat) (x : Nat) (hi : i < n) :
    cell (reorder n f x) i = cell x (f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change cell (reorder n f x + 2^n * cell x (f n)) i = _
    by_cases e : i=n
    · subst i
      exact high (reorder_lt ..) (by have := binary x (f n);omega)
    rw [low _ _ (show i<n by omega)]
    exact ih (by omega)

namespace Order
variable {n i x : Nat} (p : Order n)

def pull := reorder n p.get
def push := reorder n p.pos

theorem pull_lt (x : Nat) : p.pull x < 2^n := reorder_lt ..
theorem push_lt (x : Nat) : p.push x < 2^n := reorder_lt ..
theorem pull_bit (x : Nat) (hi : i < n) : cell (p.pull x) i = cell x (p.get i) :=
  reorder_bit _ _ hi
theorem push_bit (x : Nat) (hi : i < n) : cell (p.push x) i = cell x (p.pos i) :=
  reorder_bit _ _ hi

theorem pull_push (hx : x < 2^n) : p.pull (p.push x) = x := by
  apply ext (p.pull_lt _) hx
  intro i hi
  rw [p.pull_bit _ hi,p.push_bit _ (p.bound hi),p.pos_get hi]

theorem push_pull (hx : x < 2^n) : p.push (p.pull x) = x := by
  apply ext (p.push_lt _) hx
  intro i hi
  rw [p.push_bit _ hi,p.pull_bit _ (p.inside hi),p.get_pos hi]

theorem pull_count (x : Nat) : ones n (p.pull x) = ones n x :=
  (nsum_congr fun _ hi => p.pull_bit x hi).trans (p.sum_get (cell x))

theorem push_count (x : Nat) : ones n (p.push x) = ones n x :=
  (nsum_congr fun _ hi => p.push_bit x hi).trans (p.sum_pos (cell x))

theorem push_union {x y z : Nat} :
    Union n (p.push x) (p.push y) (p.push z) ↔ Union n x y z := by
  constructor
  · intro h i hi
    have k := h _ (p.bound hi)
    rwa [p.push_bit _ (p.bound hi),p.push_bit _ (p.bound hi),p.push_bit _ (p.bound hi),
      p.pos_get hi] at k
  · intro h i hi
    rw [p.push_bit _ hi,p.push_bit _ hi,p.push_bit _ hi]
    exact h _ (p.inside hi)

theorem push_linear : Linear p.push := by
  intro a b
  apply ext (p.push_lt _) (Nat.xor_lt_two_pow (p.push_lt _) (p.push_lt _))
  intro i hi
  rw [xor_bit,p.push_bit _ hi,p.push_bit _ hi,p.push_bit _ hi,xor_bit]

end Order

variable {I : Type} {S : Scope I} {n j x : I → Nat} {p : ∀ i, Order (n i)}

theorem read_pos (ord : VectorRead S (fun i => (p i).slots))
    (v : Reads S j) (h : ∀ i, j i < n i) :
    Reads S (fun i => (p i).pos (j i)) := by
  have len : Reads S n := ord.length.congr fun _ => Order.length _
  have cap : Poly S.n n := ord.size.le fun i => Nat.le_of_eq (p i).length.symm
  have ctx := View.pick S n
  have val : Reads (S.pick n) (fun i => (p i.1).get i.2.val) := ord.get ctx len.index
  exact (len.sum (f:=fun i l => if (p i).get l = j i then l else 0) cap
    (val.ite_eq (v.view ctx) len.index (.const _ 0))).congr fun i => ((p i).position (h i)).symm

theorem read_reorder {f : I → Nat → Nat}
    (len : Reads S n) (cap : Poly S.n n) (v : Reads S x)
    (idx : Reads (S.pick n) (fun i => f i.1 i.2.val))
    (ok : ∀ i, ∀ j < n i, f i j < n i) :
    Reads S (fun i => reorder (n i) (f i) (x i)) := by
  have ctx := View.pick S n
  have a := (Reads.const _ 2).power len.index
    ((cap.view ctx).le fun i => Nat.le_of_lt i.2.isLt)
  have b := (v.view ctx).bit idx ((cap.view ctx).le fun i => Nat.le_of_lt (ok _ _ i.2.isLt))
  exact len.sum (f:=fun i j => 2^j * cell (x i) (f i j)) cap (a.mul b)

theorem read_pull (ord : VectorRead S (fun i => (p i).slots)) (v : Reads S x) :
    Reads S (fun i => (p i).pull (x i)) := by
  have len : Reads S n := ord.length.congr fun _ => Order.length _
  exact read_reorder (f:=fun i => (p i).get) len (ord.size.le fun i => Nat.le_of_eq (p i).length.symm) v
    (ord.get (View.pick S n) len.index) fun _ _ hi => Order.bound _ hi

theorem read_push (ord : VectorRead S (fun i => (p i).slots)) (v : Reads S x) :
    Reads S (fun i => (p i).push (x i)) := by
  have len : Reads S n := ord.length.congr fun _ => Order.length _
  have ctx := View.pick S n
  exact read_reorder (f:=fun i => (p i).pos) len (ord.size.le fun i => Nat.le_of_eq (p i).length.symm) v
    (read_pos (p:=fun i => p i.1) (ord.view ctx) len.index fun i => i.2.isLt)
    fun _ _ hi => Order.inside _ hi

end MSSC.Edition2.Masks
