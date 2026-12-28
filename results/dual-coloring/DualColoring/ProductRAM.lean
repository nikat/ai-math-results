import DualColoring.FastZeta
import DualColoring.RAM

/-!
# Costed multiplication of coefficient tables

The machine materializes each intermediate rank column, including every
butterfly pass.  Each pass only needs the preceding pass, shared by all
output mask computations.  Rank products read the two transformed inputs
without recomputing either.  The bound counts arithmetic instructions,
including both a multiplication and an addition for each term of a dot
product.  All address choices are independent of the input scalars.
-/

namespace DualColoring.RAM

open Lean.Grind Convolution Square Circuit

variable {Ω F : Type} [CommSemiring F] {A B : Mem Ω F} {t : Nat}

/-- Every coefficient of a tower element is available at a fixed address. -/
def Stored (ct : ∀ a : F, a + a = 0) (t : Nat) (A : Mem Ω F)
    (x : Ω → (tower ct t).carrier) : Prop :=
  ∀ s ∈ masks (layout t), A.Has (fun w => coeff ct t (x w) s)

variable {ct : ∀ a : F, a + a = 0} {x y : Ω → (tower ct t).carrier}

theorem Stored.mono (h : Stored ct t A x) (ext : A ≤ B) : Stored ct t B x :=
  fun s hs => (h s hs).mono ext

theorem Stored.add (hx : Stored ct t A x) (hy : Stored ct t A y) :
    Build A (2^t) (fun B => Stored ct t B (fun w => x w + y w)) := by
  have h := Build.batch (masks (layout t)) 1
    (fun s (B : Mem Ω F) => B.Has (fun w => coeff ct t (x w + y w) s))
    (fun _ {_ _} ext h => h.mono ext)
    (fun s hs => by
      simp only [coeff_add]
      exact Build.add (hx s hs) (hy s hs))
  simpa only [masks_length, layout, List.length_reverse, List.length_range,
    Nat.mul_one, Stored] using h

section Transforms

private def Column (t : Nat) (A : Mem Ω F) (h : Ω → Mask → F) : Prop :=
  ∀ s ∈ masks (layout t), A.Has (fun w => h w s)

omit [CommSemiring F] in
private theorem Column.mono {h : Ω → Mask → F} (ready : Column t A h)
    (ext : A ≤ B) : Column t B h := fun s hs => (ready s hs).mono ext

private theorem onePass {h : Ω → Mask → F} (ready : Column t A h) (j : Nat) :
    Build A (2^t) (fun B => Column t B (fun w => butterfly j (h w))) := by
  have a := Build.batch (masks (layout t)) 1
    (fun s (B : Mem Ω F) => B.Has (fun w => butterfly j (h w) s))
    (fun _ {_ _} ext v => v.mono ext)
    (fun s hs => by
      by_cases m : j ∈ s
      · simp only [butterfly, m, ↓reduceIte]
        have ok : s.erase j ∈ masks (layout t) :=
          mem_masks.mpr (List.erase_sublist.trans (mem_masks.mp hs))
        exact Build.add (ready _ ok) (ready _ hs)
      · simp only [butterfly, m, ↓reduceIte]
        exact (Build.pure (P := fun B : Mem Ω F => B.Has (fun w => h w s))
          (ready _ hs)).weaken (by decide))
  simpa only [masks_length, layout, List.length_reverse, List.length_range,
    Nat.mul_one, Column] using a

private theorem allPasses {h : Ω → Mask → F} (ready : Column t A h) (d : Mask) :
    Build A (d.length * 2^t) (fun B => Column t B (fun w => sweep d (h w))) := by
  induction d with
  | nil =>
    rw [List.length_nil, Nat.zero_mul]
    exact Build.pure ready
  | cons j d ih =>
    rw [List.length_cons, Nat.succ_mul]
    exact ih.bind fun _ _ prev => onePass prev j

private def Grid (t : Nat) (A : Mem Ω F) (f : Ω → Nat → Mask → F) : Prop :=
  ∀ r ∈ List.range (t+1), Column t A (fun w => f w r)

private theorem transform {f : Ω → Nat → Mask → F} (ready : Grid t A f) :
    Build A ((t+1) * (t * 2^t))
      (fun B => Grid t B (fun w r => sweep (layout t) (f w r))) := by
  have h := Build.batch (List.range (t+1)) ((layout t).length * 2^t)
    (fun r B => Column t B (fun w => sweep (layout t) (f w r)))
    (fun _ {_ _} ext v => v.mono ext)
    (fun r hr => allPasses (ready r hr) (layout t))
  simpa only [layout, List.length_reverse, List.length_range, Grid] using h

private theorem liftTransform {h : Ω → Mask → F} (ready : Column t A h) :
    Build A ((t+1) * (t * 2^t))
      (fun B => Grid t B (fun w => columns (layout t) (h w))) := by
  apply transform (f := fun w r s => if s.length = r then h w s else 0)
  intro r _ s hs
  by_cases eq : s.length = r
  · simp only [eq, ↓reduceIte]
    exact ready s hs
  · simp only [eq, ↓reduceIte]
    exact Has.lit A 0

private theorem dot (l : List Nat) (f g : Ω → Nat → F)
    (left : ∀ i ∈ l, A.Has (fun w => f w i))
    (right : ∀ i ∈ l, A.Has (fun w => g w i)) :
    Build A (l.length * 2) (fun B => B.Has (fun w => total l (fun i => f w i * g w i))) := by
  induction l with
  | nil => exact Build.pure (Has.lit A 0)
  | cons i l ih =>
    rw [List.length_cons, Nat.succ_mul, show l.length * 2 + 2 = l.length * 2 + 1 + 1 from rfl]
    have pref := ih (fun j hj => left j (List.mem_cons_of_mem _ hj))
      (fun j hj => right j (List.mem_cons_of_mem _ hj))
    have step := pref.bind (Q := fun B => B.Has (fun w => f w i * g w i) ∧
        B.Has (fun w => total l (fun j => f w j * g w j))) (d := 1)
      fun _ ext rest =>
        (Build.mul ((left i List.mem_cons_self).mono ext)
          ((right i List.mem_cons_self).mono ext)).map fun _ ext' v => ⟨v, rest.mono ext'⟩
    exact step.bind fun _ _ p => Build.add p.1 p.2

private theorem products {f g : Ω → Nat → Mask → F} (left : Grid t A f) (right : Grid t A g) :
    Build A ((t+1) * (2^t * ((t+1) * 2)))
      (fun B => Grid t B (fun w => rowProduct (f w) (g w))) := by
  have p := Build.batch (List.range (t+1)) ((masks (layout t)).length * ((t+1)*2))
    (fun r B => Column t B (fun w => rowProduct (f w) (g w) r))
    (fun _ {_ _} ext v => v.mono ext)
    (fun r hr => Build.batch (masks (layout t)) ((t+1)*2)
      (fun s (B : Mem Ω F) => B.Has (fun w => rowProduct (f w) (g w) r s))
      (fun _ {_ _} ext v => v.mono ext)
      (fun s hs => by
        have le := List.mem_range.mp hr
        apply (dot (List.range (r+1)) (fun w i => f w i s) (fun w i => g w (r-i) s)
          (fun i hi => left i (List.mem_range.mpr (by
            have := List.mem_range.mp hi
            omega)) s hs)
          (fun i _ => right (r-i) (List.mem_range.mpr (by omega)) s hs)).weaken
        rw [List.length_range]
        omega))
  simpa only [Grid, Column, masks_length, layout, List.length_reverse, List.length_range] using p

private theorem multiply {f g : Ω → Mask → F} (left : Column t A f) (right : Column t A g) :
    Build A (8 * (t+1)^2 * 2^t)
      (fun B => Column t B (fun w => fast (layout t) (f w) (g w))) := by
  let z := (t+1) * (t * 2^t)
  let p := (t+1) * (2^t * ((t+1) * 2))
  have le : z + (z + (p + z)) ≤ 8 * (t+1)^2 * 2^t := by
    unfold z p
    grind
  refine Build.weaken ?_ le
  refine (liftTransform left).bind fun _ ext a => ?_
  refine (liftTransform (right.mono ext)).bind fun _ ext' b => ?_
  refine (products (fun i hi => (a i hi).mono ext') b).bind fun _ _ c => ?_
  refine (transform c).map fun _ _ out s hs => ?_
  have len := (mem_masks.mp hs).length_le
  simp only [layout, List.length_reverse, List.length_range] at len
  exact out s.length (List.mem_range.mpr (by omega)) s hs

end Transforms

theorem Stored.mul (hx : Stored ct t A x) (hy : Stored ct t A y) :
    Build A (8 * (t+1)^2 * 2^t) (fun B => Stored ct t B (fun w => x w * y w)) := by
  refine (multiply (f := fun w => coeff ct t (x w)) (g := fun w => coeff ct t (y w))
    (t := t) (A := A) hx hy).map fun _ _ out s hs => ?_
  simp only [coeff_mul_fast ct t _ _ hs]
  exact out s hs

end DualColoring.RAM
