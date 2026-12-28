import DualColoring.Coordinate

/-!
# Evaluation of square-zero polynomials

A free model provides structural induction and a way to extend any assignment
of square-zero elements to its ordered generator list. Both are constructed
by induction on the number of variables in Tower. No division in the
square-zero algebra is used.
-/
namespace DualColoring.Square

open Lean.Grind Lean.Grind.Semiring Projection Substitution

variable {F R S : Type} [CommSemiring F] [CommSemiring R] [CommSemiring S]

structure Hom (R S : Type) [CommSemiring R] [CommSemiring S] where
  run : R → S
  zero : run 0 = 0
  one : run 1 = 1
  add : ∀ x y, run (x + y) = run x + run y
  mul : ∀ x y, run (x * y) = run x * run y

def scalars (M : Model F R) : R → Prop := fun x => ∃ c, M.emb c = x

def embedding (M : Model F R) : Hom F R :=
  ⟨M.emb, M.zero, M.one, M.add, M.mul⟩

structure Extension (M : Model F R) (b : Hom F S) (z : List S) extends Hom R S where
  on_coeff : ∀ c, run (M.emb c) = b.run c
  on_vars : M.e.map run = z

structure Free (M : Model F R) where
  induction : ∀ P : R → Prop, (∀ c, P (M.emb c)) → (∀ x ∈ M.e, P x) →
    (∀ x y, P x → P y → P (x+y)) → (∀ x y, P x → P y → P (x*y)) → ∀ x, P x
  extend : ∀ {T : Type} [CommSemiring T] (b : Hom F T) (z : List T),
    z.length = M.e.length → Sq z → Extension M b z

def gen (M : Model F R) (i : Nat) := M.e[i]?.getD 0

variable {M : Model F R}

theorem gen_sq (i : Nat) : gen M i * gen M i = 0 := by
  unfold gen
  cases h : M.e[i]? with
  | none => exact zero_mul _
  | some x => exact M.sq x (List.mem_iff_getElem?.mpr ⟨i,h⟩)

theorem Extension.at_index {z : List R} (f : Extension M (embedding M) z) (i : Nat) :
    f.run (gen M i) = z[i]?.getD 0 := by
  refine Eq.trans (b := (M.e.map f.run)[i]?.getD 0) ?_ ?_
  · rw [List.getElem?_map, gen]
    cases M.e[i]? with
    | none => exact f.zero
    | some x => rfl
  · exact congrArg (fun l : List R => l[i]?.getD 0) f.on_vars

theorem Extension.isEndo {z : List R} (f : Extension M (embedding M) z) :
    IsEndo (scalars M) f.run := by
  refine ⟨f.zero, f.one, f.add, f.mul, ?_⟩
  rintro _ ⟨c, rfl⟩
  exact f.on_coeff c

theorem modify_sq (i : Nat) (b : R) : Sq (M.e.modify i (· * b)) := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_modify]
  have h := M.sq _ (List.getElem_mem (l := M.e) (n := j)
    (by simpa only [List.length_modify] using hj))
  split
  · generalize M.e[j]'(by simpa using hj) = y at *
    calc
      _ = y * y * (b * b) := by grind
      _ = _ := by rw [h, zero_mul]
  · exact h

namespace Free
variable (A : Free M)

def change (i : Nat) (b : R) : Extension M (embedding M) (M.e.modify i (· * b)) :=
  A.extend (embedding M) _ (List.length_modify _ _ _) (modify_sq i b)

theorem change_gen (i j : Nat) (b : R) :
    (A.change i b).run (gen M j) = if i = j then gen M j * b else gen M j := by
  rw [Extension.at_index, List.getElem?_modify, gen]
  cases M.e[j]? <;> simp [zero_mul]

/-- The list has finite rank. Out-of-range coordinates are the zero element. -/
def presentation : Presentation Nat R where
  scalar := scalars M
  x := gen M
  square := gen_sq
  generate P sc vars add mul := by
    refine A.induction P (fun c => sc _ ⟨c,rfl⟩) ?_ add mul
    intro x hx
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
    simpa only [gen, hi, Option.getD_some] using vars i
  replace i b := (A.change i b).run
  endo i b := (A.change i b).isEndo
  hit i b := by rw [A.change_gen, if_pos rfl]
  miss i b j h := by rw [A.change_gen, if_neg (Ne.symm h)]

end Free
end DualColoring.Square
