import DualColoring.Free
import DualColoring.Interpolation

/-!
# A change of basis by interpolation

To move the Vandermonde forms to the generators, interpolate the generators
as targets at the given field points. To go back, assign one label form to
each generator. Uniqueness of interpolation gives equality on generators,
then structural induction gives equality on the whole algebra.
-/
namespace DualColoring.Square
open Lean.Grind Projection Interpolation Substitution

variable {F R : Type} [Field F] [CommSemiring R] {M : Model F R}

/-- Evaluating the form commutes with any map that fixes the coefficients. -/
theorem map_form {f : R → R} (hf : IsEndo (scalars M) f)
    (e : List R) (a : F) : f (form e (M.emb a)) = form (e.map f) (M.emb a) := by
  induction e with
  | nil => exact hf.zero
  | cons x e ih =>
    rw [form, List.map_cons, form, hf.add, hf.mul, hf.fixed _ ⟨a,rfl⟩, ih]

def forms (M : Model F R) (us : List F) : List R :=
  us.map (fun u => form M.e (M.emb u))

theorem forms_sq (M : Model F R) (us : List F) : Sq (forms M us) := by
  intro x hx
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  exact form_square M.ct M.sq _

namespace Free
variable (A : Free M) {us : List F} (len : M.e.length = us.length)

def forward (A : Free M) {us : List F} (len : M.e.length = us.length) :
    Extension M (embedding M) (interpolate M.emb us M.e) :=
  A.extend (embedding M) _ ((interpolate_length M.emb len).trans len.symm)
    (interpolate_sq M.emb M.ct M.sq)

def backward (A : Free M) {us : List F} (len : M.e.length = us.length) :
    Extension M (embedding M) (forms M us) :=
  A.extend (embedding M) _ (by simp [forms, len]) (forms_sq M us)

variable (ct : ∀ u : F, u + u = 0) (hd : us.Nodup)
include ct hd

theorem forward_forms (len : M.e.length = us.length) :
    (forms M us).map (A.forward len).run = M.e := by
  rw [forms, List.map_map]
  simp only [Function.comp_def, map_form (A.forward len).isEndo, (A.forward len).on_vars]
  exact eval_interpolate M.emb M.one M.add M.mul M.ct ct hd len

theorem undo (len : M.e.length = us.length) (x : R) :
    (A.backward len).run ((A.forward len).run x) = x := by
  let h := (A.backward len).run ∘ (A.forward len).run
  have hh : IsEndo (scalars M) h :=
    (A.backward len).isEndo.comp (A.forward len).isEndo
  have fixed : (forms M us).map h = forms M us := by
    unfold h
    rw [← List.map_map, A.forward_forms ct hd len, (A.backward len).on_vars]
  have same : M.e.map h = M.e := by
    apply unisolvent M.emb M.one M.add M.mul M.ct ct hd (by rw [List.length_map, len]) len
    rw [forms, List.map_map] at fixed
    simp only [Function.comp_def, map_form hh] at fixed
    exact fixed
  change h x = x
  refine A.induction (fun z => h z = z) (fun c => hh.fixed _ ⟨c,rfl⟩) ?_ ?_ ?_ x
  · have eq : M.e.map h = M.e.map id := same.trans (List.map_id _).symm
    exact List.map_eq_map_iff.mp eq
  · intro a b ha hb
    rw [hh.add, ha, hb]
  · intro a b ha hb
    rw [hh.mul, ha, hb]

theorem redo (len : M.e.length = us.length) (x : R) :
    (A.forward len).run ((A.backward len).run x) = x := by
  let h := (A.forward len).run ∘ (A.backward len).run
  have hh : IsEndo (scalars M) h :=
    (A.forward len).isEndo.comp (A.backward len).isEndo
  have same : M.e.map h = M.e := by
    unfold h
    rw [← List.map_map, (A.backward len).on_vars, A.forward_forms ct hd len]
  change h x = x
  refine A.induction (fun z => h z = z) (fun c => hh.fixed _ ⟨c,rfl⟩) ?_ ?_ ?_ x
  · have eq : M.e.map h = M.e.map id := same.trans (List.map_id _).symm
    exact List.map_eq_map_iff.mp eq
  · intro a b ha hb
    rw [hh.add, ha, hb]
  · intro a b ha hb
    rw [hh.mul, ha, hb]

end Free
end DualColoring.Square
