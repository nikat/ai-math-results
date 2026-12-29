import HeapBounds.FiniteLaw
import HeapBounds.CloseSide
import HeapBounds.ScoreKernel

/-!
# Prices on independent pairs

A sum of products can be integrated by evaluating only functions of
one child. The factors need not be probability distributions. A factor
can vanish on an entire branch, for example on a pending return.
-/
namespace HeapBounds.Truncation.Concrete.Count
noncomputable section
set_option maxHeartbeats 2000000

inductive Products (A B : Type)
  | term (f : A → Part) (g : B → Part)
  | sum (s t : Products A B)
  | mix (n : ℕ) (p : 0 < n) (s t : Products A B)

namespace Products
variable {A B C : Type}

def read : Products A B → A → B → ℝ
  | .term f g,x,y => (f x).val*(g y).val
  | .sum s t,x,y => s.read x y + t.read x y
  | .mix n _ s t,x,y => (Prob.reciprocal n).combine (s.read x y) (t.read x y)

def flip : Products A B → Products B A
  | .term f g => .term g f
  | .sum s t => .sum s.flip t.flip
  | .mix n p s t => .mix n p s.flip t.flip

theorem read_flip (s : Products A B) (x : A) (y : B) :
    s.flip.read y x = s.read x y := by
  induction s <;> simp_all [flip,read,mul_comm]

def applyLeft (k : (A → Part) → C → Part) : Products A B → Products C B
  | .term f g => .term (k f) g
  | .sum s t => .sum (s.applyLeft k) (t.applyLeft k)
  | .mix n p s t => .mix n p (s.applyLeft k) (t.applyLeft k)

theorem read_draw {d : C → Dist A} (a : ∀ x, Exact (d x)) (s : Products A B) (x : C) (y : B) :
    (s.applyLeft fun f u => (a u).run f).read x y =
      (d x).eval (fun z => s.read z y) := by
  induction s with
  | term f g => simp only [applyLeft,read,Exact.ok,Dist.scale_right]
  | sum s t ih ij => simp only [applyLeft,read,ih,ij,Dist.add]
  | mix n p s t ih ij =>
    simp only [applyLeft,read,Prob.combine,ih,ij,Dist.add,Dist.mul]

def only (g : C → Option A) (f : A → Part) (x : C) :=
  match g x with
  | none => nat 0
  | some y => f y

theorem read_only (g : C → Option A) (s : Products A B) (x : C) (y : B) :
    (s.applyLeft (only g)).read x y =
      match g x with
      | none => 0
      | some z => s.read z y := by
  cases h : g x <;> induction s <;>
    simp_all [applyLeft,read,only,Prob.combine]

def compute {d : Dist A} {e : Dist B} (a : Exact d) (b : Exact e) :
    Products A B → Part
  | .term f g => mul (a.run f) (b.run g)
  | .sum s t => add (s.compute a b) (t.compute a b)
  | .mix n p s t =>
    mul (ratio 1 n p) (add (s.compute a b) (mul (nat (n-1)) (t.compute a b)))

theorem compute_eq {d : Dist A} {e : Dist B} (a : Exact d) (b : Exact e)
    (s : Products A B) :
    (s.compute a b).val = d.eval (fun x => e.eval (s.read x)) := by
  induction s with
  | term f g =>
    change _ = d.eval fun x => e.eval fun y => (f x).val*(g y).val
    simp only [compute,mul_val,Exact.ok,Dist.mul,Dist.scale_right]
  | sum s t ih ij =>
    change _ = d.eval fun x => e.eval fun y => s.read x y+t.read x y
    simp only [compute,add_val,ih,ij,Dist.add]
  | mix n p s t ih ij =>
    change _ = d.eval fun x => e.eval fun y =>
      (Prob.reciprocal n).combine (s.read x y) (t.read x y)
    simp only [compute,add_val,mul_val,ratio_val,nat_val,ih,ij,
      Prob.reciprocal,Prob.combine,Dist.add,Dist.mul,Nat.cast_sub p,Nat.cast_one]
    have nz : (n:ℝ) ≠ 0 := by exact_mod_cast p.ne'
    field_simp

end Products

structure Separate {A B : Type} (f : A → B → ℝ) where
  raw : Products A B
  ok : ∀ x y, raw.read x y = f x y

namespace Separate
variable {A B C : Type} {f g : A → B → ℝ}

def left {v : A → ℝ} (a : ∀ x, Value (v x)) : Separate (fun x (_ : B) => v x) :=
  ⟨.term (fun x => (a x).part) (fun _ => nat 1), by
    intro x y
    simp [Products.read,(a x).valid]⟩

def flip (s : Separate f) : Separate (fun y x => f x y) :=
  ⟨s.raw.flip,fun x y => (s.raw.read_flip y x).trans (s.ok _ _)⟩

def add (s : Separate f) (t : Separate g) : Separate (fun x y => f x y+g x y) :=
  ⟨.sum s.raw t.raw,by intros; simp only [Products.read,s.ok,t.ok]⟩

def mix (n : ℕ) (p : 0 < n) (s : Separate f) (t : Separate g) :
    Separate (fun x y => (Prob.reciprocal n).combine (f x y) (g x y)) :=
  ⟨.mix n p s.raw t.raw,by intros; simp only [Products.read,s.ok,t.ok]⟩

def draw (s : Separate f) {d : C → Dist A} (a : ∀ x, Exact (d x)) :
    Separate (fun x y => (d x).eval (fun z => f z y)) :=
  ⟨s.raw.applyLeft fun v x => (a x).run v, by
    intro x y
    rw [s.raw.read_draw a]
    exact congrArg _ (funext fun z => s.ok _ _)⟩

def map (s : Separate f) (a : C → A) : Separate (fun x y => f (a x) y) :=
  s.draw (d := fun x => Dist.point (a x)) (fun x => Exact.point (a x))

def either (s : Separate f) {h : C → B → ℝ} (t : Separate h) :
    Separate (Sum.elim f h) := by
  let l : A ⊕ C → Option A := Sum.elim some (fun _ => none)
  let r : A ⊕ C → Option C := Sum.elim (fun _ => none) some
  refine ⟨.sum (s.raw.applyLeft (Products.only l)) (t.raw.applyLeft (Products.only r)),?_⟩
  intro x y
  rw [Products.read,Products.read_only,Products.read_only]
  cases x <;> simp [l,r,s.ok,t.ok]

def mean (s : Separate f) {d : Dist A} {e : Dist B} (a : Exact d) (b : Exact e) :
    Value (d.eval (fun x => e.eval (f x))) :=
  ⟨s.raw.compute a b,(s.raw.compute_eq a b).trans
    (congrArg _ (funext fun x => congrArg _ (funext fun y => s.ok x y)))⟩
end Separate
end
end HeapBounds.Truncation.Concrete.Count

#print axioms HeapBounds.Truncation.Concrete.Count.Separate.mean
