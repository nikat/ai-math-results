import DualColoring.Table

/-!
# Butterfly implementation of ranked convolution

Each pass writes a fresh table indexed by a mask and a rank.  Reads in one
pass refer only to the preceding table.  The finite domain consists of
submasks of the layout and ranks at most its length.
-/

namespace DualColoring.Convolution

open Lean.Grind Lean.Grind.Semiring Circuit

variable {R : Type} [CommSemiring R]

/-- One bit pass on a single column of a mask table. -/
def butterfly (x : Nat) (h : Mask → R) (s : Mask) : R :=
  if x ∈ s then h (s.erase x) + h s else h s

/-- Passes in reverse layout order. -/
def sweep : Mask → (Mask → R) → Mask → R
  | [], h => h
  | x :: xs, h => butterfly x (sweep xs h)

private theorem sweep_fresh {x : Nat} {xs : Mask} (fresh : x ∉ xs)
    (h : Mask → R) (s : Mask) :
    sweep xs h (x :: s) = sweep xs (fun a => h (x :: a)) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons y ys ih =>
    have hxy : x ≠ y := fun e => fresh (by simp [e])
    have hyx := Ne.symm hxy
    have hys : x ∉ ys := fun m => fresh (List.mem_cons_of_mem _ m)
    simp only [sweep, butterfly, List.mem_cons, hyx, false_or,
      List.erase_cons_tail (by simpa using hxy : ¬(x == y) = true), ih hys]

private theorem sum_two_blocks (x : Nat) (s : Mask) (h : Mask → R) :
    total (masks (x :: s)) h =
      total (masks s) h + total (masks s) (fun a => h (x :: a)) := by
  rw [masks]
  have app (xs ys : List Mask) : total (xs ++ ys) h = total xs h + total ys h := by
    induction xs with
    | nil => rw [List.nil_append, total, add_comm 0, add_zero]
    | cons a xs ih => rw [List.cons_append, total, total, ih, add_assoc]
  rw [app]
  congr 1
  generalize masks s = l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, total, total, ih]

theorem sweep_eq {d s : Mask} (nd : d.Nodup) (hs : s ∈ masks d)
    (h : Mask → R) : sweep d h s = total (masks s) h := by
  induction d generalizing s h with
  | nil =>
    have : s = [] := by simpa [masks] using hs
    simp [this, sweep, masks, total, add_zero]
  | cons x xs ih =>
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    rw [masks, List.mem_append] at hs
    rw [sweep, butterfly]
    rcases hs with hs | hs
    · rw [if_neg (fun hx => fresh (mask_subset hs hx)), ih nd' hs]
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
      rw [if_pos List.mem_cons_self, List.erase_cons_head, sweep_fresh fresh,
        ih nd' ha, ih nd' ha, sum_two_blocks]

/-- Lift a scalar table into rank columns and transform all columns. -/
def columns (d : Mask) (f : Mask → R) (r : Nat) : Mask → R :=
  sweep d (fun a => if a.length = r then f a else 0)

/-- The scalar inner loop reads just two transformed entries per iteration. -/
def rowProduct (a b : Nat → Mask → R) (r : Nat) (s : Mask) : R :=
  total (List.range (r + 1)) (fun i => a i s * b (r - i) s)

/-- Invert the product columns and extract the diagonal. -/
def fast (d : Mask) (f g : Mask → R) (s : Mask) : R :=
  sweep d (rowProduct (columns d f) (columns d g) s.length) s

theorem fast_eq_ranked {d s : Mask} (nd : d.Nodup) (hs : s ∈ masks d)
    (f g : Mask → R) : fast d f g s = ranked f g s := by
  rw [fast, sweep_eq nd hs, ranked]
  apply total_congr
  intro u hu
  have h : u ∈ masks d := mem_masks.mpr ((mem_masks.mp hu).trans (mem_masks.mp hs))
  simp only [rowProduct, point, columns, sweep_eq nd h, zeta]

end DualColoring.Convolution

namespace DualColoring.Square

open Lean.Grind Convolution

variable {F : Type} [CommSemiring F] (ct : ∀ a : F, a + a = 0)

theorem coeff_mul_fast (t : Nat) (x y : (tower ct t).carrier)
    {s : Mask} (hs : s ∈ masks (layout t)) :
    coeff ct t (x * y) s = fast (layout t) (coeff ct t x) (coeff ct t y) s :=
  (coeff_mul_ranked ct t x y hs).trans (fast_eq_ranked (layout_nodup t) hs _ _).symm

end DualColoring.Square
