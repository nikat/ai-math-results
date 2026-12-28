import DualColoring.Rebase

/-!
# Elementary changes of the ordered generator list

A row instruction replaces one generator by a linear combination of two
generators. The induced endomorphisms act in reverse instruction order on an
algebra element. This also covers instructions with coinciding indices.
-/
namespace DualColoring.Square
open Lean.Grind Lean.Grind.Semiring Projection Substitution

structure Move (F : Type) where
  i : Nat
  j : Nat
  c : F
  d : F

namespace Move
variable {F R : Type} [CommSemiring R]

def step (b : F → R) (m : Move F) (e : List R) : List R :=
  e.set m.i (b m.c * e[m.i]?.getD 0 + b m.d * e[m.j]?.getD 0)

def run (b : F → R) : List (Move F) → List R → List R
  | [], e => e
  | m :: ms, e => run b ms (step b m e)

theorem step_length (b : F → R) (m : Move F) (e : List R) :
    (step b m e).length = e.length := by simp [step]

theorem run_length (b : F → R) (ms : List (Move F)) (e : List R) :
    (run b ms e).length = e.length := by
  induction ms generalizing e <;> simp [run, step_length, *]

theorem run_append (b : F → R) (ms ns : List (Move F)) (e : List R) :
    run b (ms ++ ns) e = run b ns (run b ms e) := by
  induction ms generalizing e <;> simp [run, *]

variable [CommSemiring F] {M : Model F R}

theorem step_sq (M : Model F R) (m : Move F) : Sq (step M.emb m M.e) := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with h | rfl
  · exact M.sq x h
  · change (M.emb m.c * gen M m.i + M.emb m.d * gen M m.j) *
      (M.emb m.c * gen M m.i + M.emb m.d * gen M m.j) = 0
    rw [Circuit.sq_add M.ct]
    calc
      _ = M.emb m.c * M.emb m.c * (gen M m.i * gen M m.i) +
          M.emb m.d * M.emb m.d * (gen M m.j * gen M m.j) := by grind
      _ = 0 := by rw [gen_sq, gen_sq, mul_zero, mul_zero, add_zero]

def extend (A : Free M) (m : Move F) : Extension M (embedding M) (step M.emb m M.e) :=
  A.extend (embedding M) _ (step_length _ _ _) (step_sq M m)

theorem extend_hit (A : Free M) (m : Move F) (h : m.i < M.e.length) :
    (extend A m).run (gen M m.i) =
      M.emb m.c * gen M m.i + M.emb m.d * gen M m.j := by
  rw [Extension.at_index, step, List.getElem?_set_self h]
  rfl

theorem extend_miss (A : Free M) (m : Move F) (k : Nat) (h : k ≠ m.i) :
    (extend A m).run (gen M k) = gen M k := by
  rw [Extension.at_index, step, List.getElem?_set_ne h.symm]
  rfl

/-- The final row instruction acts first on the input polynomial. -/
def apply (A : Free M) (ms : List (Move F)) (x : R) : R :=
  ms.foldr (fun m y => (extend A m).run y) x

theorem apply_end (A : Free M) (ms : List (Move F)) :
    IsEndo (scalars M) (apply A ms) := by
  induction ms with
  | nil => exact IsEndo.id _
  | cons m ms ih => exact (extend A m).isEndo.comp ih

private theorem map_row {f : R → R} (hf : IsEndo (scalars M) f)
    (m : Move F) (e : List R) : (step M.emb m e).map f = step M.emb m (e.map f) := by
  have get (i : Nat) : (e.map f)[i]?.getD 0 = f (e[i]?.getD 0) := by
    rw [List.getElem?_map]
    cases e[i]?
    · exact hf.zero.symm
    · rfl
  rw [step, step, List.map_set, hf.add, hf.mul, hf.mul, hf.fixed _ ⟨m.c,rfl⟩,
      hf.fixed _ ⟨m.d,rfl⟩, get, get]

theorem map_run {f : R → R} (hf : IsEndo (scalars M) f)
    (ms : List (Move F)) (e : List R) :
    (run M.emb ms e).map f = run M.emb ms (e.map f) := by
  induction ms generalizing e with
  | nil => rfl
  | cons m ms ih => rw [run, run, ih, map_row hf]

theorem apply_vars (A : Free M) (ms : List (Move F)) :
    M.e.map (apply A ms) = run M.emb ms M.e := by
  induction ms with
  | nil => exact List.map_id _
  | cons m ms ih =>
    change M.e.map ((extend A m).run ∘ apply A ms) = _
    rw [← List.map_map, ih, map_run (extend A m).isEndo, (extend A m).on_vars, run]

theorem apply_eq (A : Free M) (ms : List (Move F)) {z : List R}
    (f : Extension M (embedding M) z) (h : run M.emb ms M.e = z) :
    apply A ms = f.run := by
  have he := apply_end A ms
  have hv : M.e.map (apply A ms) = M.e.map f.run := by
    rw [apply_vars, h, f.on_vars]
  funext y
  refine A.induction (fun x => apply A ms x = f.run x) ?_
    (List.map_eq_map_iff.mp hv) ?_ ?_ y
  · intro c
    rw [he.fixed _ ⟨c,rfl⟩, f.on_coeff]
    rfl
  · intro a b ha hb
    rw [he.add, f.add, ha, hb]
  · intro a b ha hb
    rw [he.mul, f.mul, ha, hb]

end Move
end DualColoring.Square
