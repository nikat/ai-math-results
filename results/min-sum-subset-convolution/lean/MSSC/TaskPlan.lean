import MSSC.SortedCover
import MSSC.ProfileBlock

/-! A plan chooses the ordinary suffix, a local prefix/suffix pattern
and the number of copies after the role permutation. The outer prefix
is determined by subtraction. No order families are supplied by the
caller. -/
namespace MSSC.Covering
open Mixed Cells

structure TaskPlan (w : List Tint) where
  suffix : List Tint
  block : Shape
  copies : Nat
  fits : OuterFits w suffix block copies

namespace TaskPlan
variable {w : List Tint}

def outer (a : TaskPlan w) : List Tint := remainder w a.suffix a.block a.copies

def shape (a : TaskPlan w) := a.outer :: a.suffix :: fine a.block a.copies

theorem profile (a : TaskPlan w) : w.Perm a.shape.flatten :=
  remainder_prefix_perm a.fits

def layout (a : TaskPlan w) : Layout w where
  shape := a.shape
  profile := a.profile
  family := twoStage a.outer a.suffix a.block a.copies w.length a.profile.length_eq

theorem bound (a : TaskPlan w) :
    a.layout.family.orders.length * partCount a.layout.shape ≤
      redundancy w.length a.block.flatten.length a.copies * classCount w := by
  rw [classCount_perm a.profile]
  exact twoStage_bound a.outer a.suffix a.block a.copies w.length a.profile.length_eq

def plain (w : List Tint) : TaskPlan w :=
  ⟨w,[],0,fun i => by simp⟩

def maximal (w : List Tint) (Z X : List Tint) : TaskPlan w :=
  ⟨[],[Z,X],maxBlocks w [] [Z,X], maxBlocks_fits (fun _ => by simp) _⟩

/-- Rational target counts with a common denominator. -/
def rounded (s : Tint → Nat) (d t : Nat) (hd : 0 < d) (B : Shape)
    (cap : ∀ i : Tint, s i + t * B.flatten.count i ≤ d*w.count i) : TaskPlan w :=
  ⟨regionWord (fun i => s i/d),B,t/d,roundedOuterFits hd cap⟩

/-- A zero-block plan avoids constructing the large fixed block, even
when the caller uses strict evaluation. -/
def delayed (B : Unit → Shape) (y : List Tint) (b : Nat)
    (cap : OuterFits w y (B ()) b) : TaskPlan w :=
  match b with
  | 0 => ⟨y,[],0,fun i => by simpa using cap i⟩
  | k+1 => ⟨y,B (),k+1,cap⟩

theorem delayed_bound (B : Unit → Shape) (y : List Tint) (b L : Nat)
    (cap : OuterFits w y (B ()) b) (len : (B ()).flatten.length = L) :
    let a := delayed B y b cap
    a.layout.family.orders.length * partCount a.layout.shape ≤
      redundancy w.length L b * classCount w := by
  apply Nat.le_trans (delayed B y b cap).bound
  apply Nat.le_of_eq
  apply congrArg (fun k => k * classCount w)
  cases b with
  | zero => rfl
  | succ k => exact congrArg (fun m => redundancy w.length m (k+1)) len

def manuscript (y : List Tint) (b : Nat)
    (cap : ∀ i : Tint, y.count i + b*(profileZ i + profileX i) ≤ w.count i) : TaskPlan w :=
  delayed (fun _ => profileBlock) y b (fun i => by rw [profileBlock_count]; exact cap i)

theorem manuscript_bound (y : List Tint) (b : Nat)
    (cap : ∀ i : Tint, y.count i + b*(profileZ i + profileX i) ≤ w.count i) :
    let a := manuscript (w:=w) y b cap
    a.layout.family.orders.length * partCount a.layout.shape ≤
      redundancy w.length (56367446 * 10^7) b * classCount w :=
  delayed_bound (w:=w) (fun _ => profileBlock) y b _
    (fun i => by rw [profileBlock_count]; exact cap i) profileBlock_length

end TaskPlan

abbrev Policy := ∀ w : List Tint, TaskPlan w

def designOf (p : Policy) : Design := fun q => (p (orderedType q)).layout

def taskCover (n : Nat) (p : Policy) : Cover (@Legal n) := sortedCover n (designOf p)

theorem taskCover_correct {n : Nat} (p : Policy) (β : Nat) (f g : Table n)
    (hf : Bounded β f) (hg : Bounded β g) :
    result β (Greedy.reportOnly β f g (taskCover n p)) = reference f g :=
  sortedCover_correct (designOf p) _ _ _ hf hg

theorem taskCover_lower (n : Nat) (p : Policy) :
    3^n ≤ (taskCover n p).groups.flatten.length := sortedCover_lower _ _

theorem taskCover_type (q : List Tint) (p : Policy) :
    let a := p (orderedType q)
    let cs := orderedCells q.length q a.layout
    cs.length * numCuts a.shape ≤
      redundancy q.length a.block.flatten.length a.copies * classCount q := by
  let a := p (orderedType q)
  have h := a.bound
  rw [show (orderedType q).length = q.length from List.length_map _,
      show classCount (orderedType q) = classCount q from (sortRoles q).classCount q] at h
  dsimp only
  rw [orderedCells_length,Nat.mul_assoc,show a.shape = a.layout.shape from rfl,paired_factor]
  exact h

end MSSC.Covering
