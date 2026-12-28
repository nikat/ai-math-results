import DualColoring.Free
import DualColoring.Dual

/-!
# The finite square-zero algebra

Rank zero consists of scalars. Each additional variable splits the coefficient
table into two blocks and imposes a square-zero relation. Freeness here is
proved by constructing the extension of any list of square-zero images.
-/

namespace DualColoring.Square
open Lean.Grind Lean.Grind.Semiring Projection

variable {F R S : Type} [CommSemiring F] [CommSemiring R] [CommSemiring S]

def base (ct : ∀ x : F, x + x = 0) : Model F F where
  emb := id
  zero := rfl
  one := rfl
  add _ _ := rfl
  mul _ _ := rfl
  ct := ct
  e := []
  sq := by simp [Sq]
  top := id
  top_zero := rfl
  top_add _ _ := rfl
  full := mul_one
  short _ xs _ h := by simp at h

def baseFree (ct : ∀ x : F, x + x = 0) : Free (base ct) where
  induction _ h _ _ _ := h
  extend b _z len _ := {
    toHom := b
    on_coeff := fun _ => rfl
    on_vars := (List.eq_nil_of_length_eq_zero len).symm
  }

/-- Send the new generator to z and apply the old homomorphism to both halves. -/
def adjoin (f : Hom R S) (z : S) (hz : z * z = 0) : Hom (Dual R) S where
  run x := f.run x.lo + z * f.run x.hi
  zero := by simp [f.zero, mul_zero, add_zero]
  one := by simp [f.one, f.zero, mul_zero, add_zero]
  add x y := by
    simp only [lo_add, hi_add, f.add]
    grind
  mul x y := by
    simp only [lo_mul, hi_mul, f.add, f.mul]
    symm
    calc
      _ = f.run x.lo * f.run y.lo +
          z * (f.run x.lo * f.run y.hi + f.run x.hi * f.run y.lo) +
          (z * z) * (f.run x.hi * f.run y.hi) := by grind
      _ = _ := by rw [hz, zero_mul, add_zero]

theorem adjoin_lift (f : Hom R S) (z : S) (hz : z * z = 0) (x : R) :
    (adjoin f z hz).run (lift x) = f.run x := by
  simp [adjoin, f.zero, mul_zero, add_zero]

theorem adjoin_eps (f : Hom R S) (z : S) (hz : z * z = 0) :
    (adjoin f z hz).run (eps R) = z := by
  change f.run 0 + z * f.run 1 = z
  rw [f.zero, f.one, mul_one, add_comm, add_zero]

def growFree {M : Model F R} (A : Free M) : Free (grow M) where
  induction P coeff vars add mul := by
    have prev : ∀ u, P (lift u) := by
      apply A.induction (fun u => P (lift u)) coeff
      · intro x hx
        exact vars _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
      · intro x y hx hy
        rw [lift_add]; exact add _ _ hx hy
      · intro x y hx hy
        rw [lift_mul]; exact mul _ _ hx hy
    intro u
    rw [decompose u]
    exact add _ _ (prev _) (mul _ _ (vars _ (List.mem_cons_self ..)) (prev _))
  extend b zs len sq := by
    cases zs with
    | nil => simp [grow] at len
    | cons z zs =>
      have l : zs.length = M.e.length := by simpa [grow] using len
      have zz := sq z (by simp)
      let f := A.extend b zs l (fun x hx => sq x (by simp [hx]))
      refine {toHom := adjoin f.toHom z zz, on_coeff := ?_, on_vars := ?_}
      · intro c
        exact (adjoin_lift f.toHom z zz (M.emb c)).trans (f.on_coeff c)
      · change (eps R :: M.e.map lift).map (adjoin f.toHom z zz).run = z :: zs
        rw [List.map_cons, adjoin_eps, List.map_map]
        have e : (adjoin f.toHom z zz).run ∘ lift = f.run :=
          funext (adjoin_lift f.toHom z zz)
        rw [e, f.on_vars]

/-- Package the recursively defined carrier with its operations. -/
structure Algebra (F : Type) [CommSemiring F] (t : Nat) where
  carrier : Type
  [ring : CommSemiring carrier]
  model : Model F carrier
  rank : model.e.length = t
  free : Free model

attribute [instance] Algebra.ring

def tower (ct : ∀ x : F, x + x = 0) : (t : Nat) → Algebra F t
  | 0 => { carrier := F, model := base ct, rank := rfl, free := baseFree ct }
  | t+1 =>
    let A := tower ct t
    { carrier := Dual A.carrier
      model := grow A.model
      rank := by simp [grow, A.rank]
      free := growFree A.free }

end DualColoring.Square
