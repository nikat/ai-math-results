import MSSC.SuffixApply

/-!
Materialize one prepared table shared by all output words in a batch.
The product counter counts only the pointwise products of transformed
input values, one per rank term per ordinary suffix position. The cost
of applying the factor matrices is separate.
-/
namespace MSSC.Suffix
open Mask Tensor

inductive ArrayTree (α : Type) : Nat → Type where
  | leaf (v : α) : ArrayTree α 0
  | fork {n : Nat} (l h : ArrayTree α n) : ArrayTree α (n+1)

namespace ArrayTree
variable {α : Type} {n : Nat}

def read : {n : Nat} → ArrayTree α n → Addr n → α
  | 0, .leaf v, .nil => v
  | _+1, .fork l _, .cons false t => l.read t
  | _+1, .fork _ h, .cons true t => h.read t

def fill : (n : Nat) → (Addr n → List α) → ArrayTree (List α) n × Nat
  | 0, f =>
    let vs := f .nil
    (.leaf vs,vs.length)
  | n+1, f =>
    let lo := fill n (fun s => f (.cons false s))
    let hi := fill n (fun s => f (.cons true s))
    (.fork lo.1 hi.1,lo.2+hi.2)

theorem fill_read (n : Nat) (f : Addr n → List α) (s : Addr n) :
    (fill n f).1.read s = f s := by
  induction n with
  | zero => cases s; rfl
  | succ n ih =>
    cases s with
    | cons e s => cases e <;> exact ih _ _

theorem fill_size (n : Nat) (f : Addr n → List α) (k : Nat) (h : ∀ s, (f s).length = k) :
    (fill n f).2 = 2^n*k := by
  induction n with
  | zero => simpa [fill] using h .nil
  | succ n ih =>
    simp only [fill]
    rw [ih _ (fun s => h (.cons false s)),ih _ (fun s => h (.cons true s)),
      Nat.pow_succ,Nat.mul_two,Nat.add_mul]

end ArrayTree

variable {X Y Z : Type} {n b : Nat}

abbrev Cache (Z : Type) (b n : Nat) :=
  ArrayTree (List (((Fin b → Z) → Int) × Int)) n

def present (A : List (Term X Y Z b)) (u v : Nat) (xs : Columns X b n)
    (ys : Columns Y b n) : Cache Z b n × Nat :=
  let x := forward u xs
  let y := forward v ys
  ArrayTree.fill n (fun s => prepare A (project x s) (project y s))

def extract (t : Cache Z b n) (z : Fin b → Z) : Cube n :=
  (Cube.init n (fun s => dot (t.read s) (fun f => f z))).mobius

def batch (A : List (Term X Y Z b)) (u v : Nat) (xs : Columns X b n)
    (ys : Columns Y b n) (zs : List (Fin b → Z)) : List (Cube n) × Nat :=
  let t := present A u v xs ys
  (zs.map (extract t.1), t.2)

theorem present_size (A : List (Term X Y Z b)) (u v : Nat)
    (xs : Columns X b n) (ys : Columns Y b n) :
    (present A u v xs ys).2 = 2^n * A.length :=
  ArrayTree.fill_size _ _ _ (fun _ => prepare_length ..)

theorem extract_eq (A : List (Term X Y Z b)) (u v : Nat)
    (xs : Columns X b n) (ys : Columns Y b n) (z : Fin b → Z) :
    extract (present A u v xs ys).1 z = evaluate A u v xs ys z := by
  simp only [extract,present,ArrayTree.fill_read,evaluate,applyList]

theorem batch_spec {T : X → Y → Z → Int} {A : List (Term X Y Z b)}
    (ok : Represents T A) (u v : Nat) (xs : Columns X b n)
    (ys : Columns Y b n) (zs : List (Fin b → Z)) :
    let out := batch A u v xs ys zs
    out.2 = 2^n*A.length ∧
    ∀ s : Addr n, weight s = u+v →
      out.1.map (fun x => x.atMask s) = zs.map (fun z => disjointSum T u v xs ys z s) := by
  refine ⟨present_size A u v xs ys,?_⟩
  intro s hs
  simp only [batch,List.map_map,Function.comp_def,extract_eq,evaluate_correct ok u v xs ys _ s hs]

/-- The rank assumption appears here, separately from correctness. One
block suffices for every power, suffix size, input and output list. -/
theorem batch_profile {T : X → Y → Z → Int} {first : List (Term X Y Z 1)}
    (base : Represents T first) (rank : Profile.RankInput T) :
    ∃ (j : Nat) (hj : 0 < j) (A : List (Term X Y Z j)),
      ∀ (b n u v : Nat) (xs : Columns X b n) (ys : Columns Y b n) (zs : List (Fin b → Z)),
        let D := fun r : Fin j => Profile.shortPlan first r.val
        let out := batch (assemble hj A D b) u v xs ys zs
        out.2 ≤ 2^n * (remainderCap D * (2^Profile.budgetBits)^b) ∧
        ∀ s : Addr n, weight s = u+v →
          out.1.map (fun x => x.atMask s) = zs.map (fun z => disjointSum T u v xs ys z s) := by
  obtain ⟨j,hj,A,_,_,works⟩ := Profile.uniformBlock T base rank
  refine ⟨j,hj,A,?_⟩
  intro b n u v xs ys zs
  obtain ⟨ok,cap⟩ := works b
  obtain ⟨size,good⟩ := batch_spec ok u v xs ys zs
  exact ⟨Nat.le_trans (Nat.le_of_eq size) (Nat.mul_le_mul_left _ cap),good⟩

end MSSC.Suffix
