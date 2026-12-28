import DualColoring.Sieve

/-!
# From conditioned samples to a product of edge tags

The sample lists may be short. Both lookup and evaluation then use
the same zero padding. Only the names must be distinct and cover the
support of the term being evaluated.
-/

namespace DualColoring.Sieve

open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring

variable {F : Type} [CommSemiring F]

private def pick (fallback : Edge → F) : List Edge → List F → Edge → F
  | [], _, e => fallback e
  | a :: es, xs, e => if a = e then xs.headD 0 else pick fallback es xs.tail e

/-- Look up the value of an edge in the two independent lists of draws. -/
def tagValue (chosen outside : List Edge) (xs ys : List F) (e : Edge) : F :=
  pick (pick (fun _ => 0) outside ys) chosen xs e

private theorem pick_miss (fallback : Edge → F) (es : List Edge) (xs : List F)
    (e : Edge) (h : e ∉ es) : pick fallback es xs e = fallback e := by
  induction es generalizing xs with
  | nil => rfl
  | cons a es ih =>
    have hne : a ≠ e := fun eq => h (by simp [eq])
    rw [pick, if_neg hne]
    exact ih _ fun he => h (by simp [he])

private theorem scale_fold (s : List Edge) (c : F) (es : List Edge) (xs : List F)
    (f fallback : Edge → F) (hd : es.Nodup)
    (h : ∀ e ∈ es, f e = pick fallback es xs e) :
    Detection.scale s c es xs =
      ((es.filter (fun e => decide (e ∈ s))).map f).foldr (· * ·) c := by
  induction es generalizing xs with
  | nil => rfl
  | cons a es ih =>
    obtain ⟨ha, nd⟩ := List.nodup_cons.mp hd
    have eq : f a = xs.headD 0 := by rw [h a (by simp), pick, if_pos rfl]
    have ht : ∀ e ∈ es, f e = pick fallback es xs.tail e := by
      intro e he
      have hne : a ≠ e := fun eq => ha (eq.symm ▸ he)
      rw [h e (by simp [he]), pick, if_neg hne]
    simp only [Detection.scale, ih _ nd ht, List.filter_cons, decide_eq_true_eq]
    split
    · rw [List.map_cons, List.foldr_cons, eq]
    · rfl

private theorem product_comm (x y z : F) :
    y * (x * z) = x * (y * z) := by
  rw [← mul_assoc, mul_comm y x, mul_assoc]

private theorem fold_mul (xs : List F) (c : F) :
    xs.foldr (· * ·) c = c * xs.foldr (· * ·) 1 := by
  induction xs with
  | nil => exact (mul_one c).symm
  | cons a xs ih => rw [List.foldr_cons, List.foldr_cons, ih, product_comm]

private theorem filter_perm {s ns : List Edge} (hs : s.Nodup) (hd : ns.Nodup)
    (cover : s ⊆ ns) : (ns.filter fun e => decide (e ∈ s)).Perm s := by
  have hf : (ns.filter fun e => decide (e ∈ s)).Nodup := hd.sublist List.filter_sublist
  apply List.perm_iff_count.mpr
  intro e
  rw [hf.count, hs.count]
  by_cases he : e ∈ s
  · simp [he, cover he]
  · simp [he]

/-- The two conditioned scans evaluate a single product in the order
of the term's support, irrespective of the order of the samples. -/
theorem scale_eq_product {s chosen outside : List Edge} (c : F) (xs ys : List F)
    (hs : s.Nodup) (hd : (chosen ++ outside).Nodup) (cover : s ⊆ chosen ++ outside) :
    Detection.scale s (Detection.scale s c outside ys) chosen xs =
      c * (s.map (tagValue chosen outside xs ys)).foldr (· * ·) 1 := by
  obtain ⟨hc, ho, sep⟩ := List.nodup_append.mp hd
  let f := tagValue chosen outside xs ys
  let g := pick (fun _ => (0 : F)) outside ys
  have hx : ∀ e ∈ chosen, f e = pick g chosen xs e := fun _ _ => rfl
  have hy : ∀ e ∈ outside, f e = pick (fun _ => 0) outside ys e := by
    intro e he
    exact pick_miss g chosen xs e (fun mem => sep e mem e he rfl)
  rw [scale_fold s _ chosen xs f g hc hx, scale_fold s c outside ys f _ ho hy,
    ← List.foldr_append, ← List.map_append, ← List.filter_append]
  have hp := (filter_perm hs hd cover).map f
  rw [hp.foldr_eq' (f := (· * ·)) (fun x _ y _ z => product_comm x y z) c]
  exact fold_mul _ c

end DualColoring.Sieve
