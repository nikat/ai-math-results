import MSSC.UnionProduct
import MSSC.TransformCost
import MSSC.Apply

/-!
Apply the tensor at each transformed suffix position. Duplicate input
words are permitted. No uniqueness of a contribution or positivity of
the factors is used. The target is the defining sum over input words
and disjoint suffix pairs, including the tensor coefficient.
-/
namespace MSSC.Suffix
open Mask Tensor

universe u v w
variable {n b : Nat} {I : Type u} {X : Type u} {Y : Type v} {Z : Type w}

def sumList (xs : List I) (f : I → Int) := (xs.map f).sum

theorem sumList_congr {xs : List I} {f g : I → Int} (h : ∀ x, f x = g x) :
    sumList xs f = sumList xs g := by rw [funext h]

theorem sumList_mul (xs : List I) (c : Int) (f : I → Int) :
    c * sumList xs f = sumList xs (fun x => c * f x) := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    change c * (f x + sumList xs f) = c * f x + _
    rw [Int.mul_add,ih]
    rfl

theorem down_add (s : Addr n) (f g : Addr n → Int) :
    down (fun a => f a + g a) s = down f s + down g s := by
  unfold down
  rw [←sum_add]
  apply congrArg (addressSum n)
  funext a
  cases subset a s <;> simp

theorem down_sumList (xs : List I) (F : I → Addr n → Int) (s : Addr n) :
    down (fun a => sumList xs (fun i => F i a)) s = sumList xs (fun i => down (F i) s) := by
  induction xs with
  | nil => simp [down,sumList,sum_zero]
  | cons x xs ih =>
    change down (fun a => F x a + sumList xs (fun i => F i a)) s =
      down (F x) s + sumList xs (fun i => down (F i) s)
    rw [down_add,ih]

theorem down_scale (s : Addr n) (c : Int) (f : Addr n → Int) :
    down (fun a => f a * c) s = down f s * c := by
  unfold down
  rw [←sum_right]
  apply congrArg (addressSum n)
  funext a
  cases subset a s <;> simp

abbrev Columns (X : Type u) (b n : Nat) := List ((Fin b → X) × Cube n)

def forward (k : Nat) (xs : Columns X b n) : Columns X b n :=
  xs.map fun x => (x.1,(Cube.init n (layer k x.2.atMask)).zeta)

def project (xs : Columns X b n) (s : Addr n) : Inputs X b :=
  xs.map fun x => (x.1,x.2.atMask s)

theorem projected_dot (k : Nat) (xs : Columns X b n) (s : Addr n) (f : (Fin b → X) → Int) :
    dot (project (forward k xs) s) f =
      sumList xs (fun x => down (layer k x.2.atMask) s * f x.1) := by
  have eq (f : Addr n → Int) : (Cube.init n f).atMask = f := funext (Cube.atMask_init n f)
  simp only [dot,project,forward,List.map_map,Function.comp_def,Cube.atMask_zeta,eq,sumList]

def pairAt (T : X → Y → Z → Int) (u v : Nat) (xs : Columns X b n)
    (ys : Columns Y b n) (z : Fin b → Z) (s : Addr n) :=
  sumList xs fun x => sumList ys fun y =>
    unionSum (layer u x.2.atMask) (layer v y.2.atMask) s *
      product b (fun i => T (x.1 i) (y.1 i) (z i))

theorem down_pairAt (T : X → Y → Z → Int) (u v : Nat) (xs : Columns X b n)
    (ys : Columns Y b n) (z : Fin b → Z) (s : Addr n) :
    down (pairAt T u v xs ys z) s =
      dense T (project (forward u xs) s) (project (forward v ys) s) z := by
  unfold pairAt
  rw [down_sumList,dense,projected_dot]
  apply sumList_congr
  intro x
  rw [down_sumList,projected_dot,sumList_mul]
  apply sumList_congr
  intro y
  rw [down_scale,down_unionSum,Int.mul_assoc]

/-- One transform of each input column, followed by a rank contraction
at every position and one inversion of the requested output column. -/
def evaluate (A : List (Term X Y Z b)) (u v : Nat) (xs : Columns X b n)
    (ys : Columns Y b n) (z : Fin b → Z) : Cube n :=
  let x := forward u xs
  let y := forward v ys
  (Cube.init n (fun s => applyList A (project x s) (project y s) z)).mobius

def disjointSum (T : X → Y → Z → Int) (u v : Nat) (xs : Columns X b n)
    (ys : Columns Y b n) (z : Fin b → Z) (s : Addr n) :=
  sumList xs fun x => sumList ys fun y =>
    cutSum u v x.2.atMask y.2.atMask s * product b (fun i => T (x.1 i) (y.1 i) (z i))

theorem evaluate_eq {T : X → Y → Z → Int} {A : List (Term X Y Z b)}
    (ok : Represents T A) (u v : Nat) (xs : Columns X b n)
    (ys : Columns Y b n) (z : Fin b → Z) :
    evaluate A u v xs ys z = Cube.init n (pairAt T u v xs ys z) := by
  let F := pairAt T u v xs ys z
  have e : Cube.init n (fun s =>
      applyList A (project (forward u xs) s) (project (forward v ys) s) z) =
      (Cube.init n F).zeta := by
    apply Cube.ext
    intro s
    rw [Cube.atMask_init,applyList_correct ok,Cube.atMask_zeta,
      show (Cube.init n F).atMask = F from funext (Cube.atMask_init n F)]
    exact (down_pairAt T u v xs ys z s).symm
  dsimp only [evaluate]
  rw [e,Cube.mobius_zeta]

theorem evaluate_correct {T : X → Y → Z → Int} {A : List (Term X Y Z b)}
    (ok : Represents T A) (u v : Nat) (xs : Columns X b n)
    (ys : Columns Y b n) (z : Fin b → Z) (s : Addr n) (hs : weight s = u+v) :
    (evaluate A u v xs ys z).atMask s = disjointSum T u v xs ys z s := by
  rw [evaluate_eq ok,Cube.atMask_init]
  apply sumList_congr
  intro x
  apply sumList_congr
  intro y
  rw [restricted_union _ _ _ _ _ hs]

end MSSC.Suffix
