import DualColoring.Circuit

/-!
# Ranked subset convolution in characteristic two

We prove the coefficient identity for arbitrary tables on finite masks.
The transforms are specified by finite sums. This proof does not identify
a particular imperative implementation of a zeta sweep.
-/

namespace DualColoring.Convolution

open Lean.Grind
open Lean.Grind.Semiring Lean.Grind.CommSemiring
open DualColoring.Circuit

variable {R : Type} [CommSemiring R]

abbrev Mask := List Nat

/-- Enumerate the submasks of an ordered mask, preserving its order. -/
def masks : Mask → List Mask
  | [] => [[]]
  | x :: s => masks s ++ (masks s).map (x :: ·)

theorem masks_length (s : Mask) : (masks s).length = 2^s.length := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [masks, List.length_append, List.length_map, ih, List.length_cons, Nat.pow_succ]
    omega

theorem mem_masks {s a : Mask} : a ∈ masks s ↔ a.Sublist s := by
  induction s generalizing a with
  | nil => simp [masks]
  | cons x s ih =>
    rw [masks, List.mem_append, List.mem_map, List.sublist_cons_iff, ih]
    simp only [ih]
    constructor
    · rintro (h | ⟨b, hb, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, rfl, hb⟩
    · rintro (h | ⟨b, rfl, hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, hb, rfl⟩

theorem mask_subset {s a : Mask} (ha : a ∈ masks s) : a ⊆ s :=
  (mem_masks.mp ha).subset

theorem masks_nodup {s : Mask} (nd : s.Nodup) : (masks s).Nodup := by
  induction s with
  | nil => simp [masks]
  | cons x s ih =>
    obtain ⟨hx, hs⟩ := List.nodup_cons.mp nd
    rw [masks, List.nodup_append]
    refine ⟨ih hs, ?_, ?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (ih hs).imp (fun h he => h (List.cons.inj he).2)
    · intro a ha b hb hab
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      subst a
      exact hx (mask_subset ha List.mem_cons_self)

section Sums

variable {α β : Type}

private theorem sum_append (l r : List α) (f : α → R) :
    total (l ++ r) f = total l f + total r f := by
  induction l with
  | nil => rw [List.nil_append, total, add_comm 0, add_zero]
  | cons a l ih => rw [List.cons_append, total, total, ih, add_assoc]

private theorem sum_map (l : List α) (g : α → β) (f : β → R) :
    total (l.map g) f = total l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, total, total, ih]

private theorem sum_zero (l : List α) : total l (fun _ => (0 : R)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [total, ih, add_zero]

private theorem sum_add (l : List α) (f g : α → R) :
    total l (fun a => f a + g a) = total l f + total l g := by
  induction l with
  | nil => exact (add_zero _).symm
  | cons a l ih =>
    simp only [total, ih]
    grind

private theorem sum_swap (l : List α) (r : List β) (f : α → β → R) :
    total l (fun a => total r (f a)) = total r (fun b => total l (fun a => f a b)) := by
  induction l with
  | nil => exact (sum_zero _).symm
  | cons a l ih =>
    simp only [total, ih, sum_add]

private theorem sum_one_index (l : List Nat) (nd : l.Nodup) (i : Nat) (f : Nat → R) :
    total l (fun j => if i = j then f j else 0) = if i ∈ l then f i else 0 := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp nd
    rw [total, ih hd]
    by_cases h : i = x
    · subst i
      simp [hx, add_zero]
    · rw [if_neg h, add_comm 0, add_zero]
      simp [h]

private theorem sum_masks (x : Nat) (s : Mask) (f : Mask → R) :
    total (masks (x :: s)) f =
      total (masks s) f + total (masks s) (fun a => f (x :: a)) := by
  rw [masks, sum_append, sum_map]

end Sums

/-- The rank-r zeta entry at mask s. -/
def zeta (f : Mask → R) (s : Mask) (r : Nat) : R :=
  total (masks s) (fun a => if a.length = r then f a else 0)

/-- Coefficient k of the product of the two rank polynomials at s. -/
def point (f g : Mask → R) (s : Mask) (k : Nat) : R :=
  total (List.range (k + 1)) (fun i => zeta f s i * zeta g s (k - i))

/-- Product pairs before imposing a union constraint. -/
def pairs (s : Mask) (F : Mask → Mask → R) : R :=
  total (masks s) (fun a => total (masks s) (F a))

theorem point_eq (f g : Mask → R) (s : Mask) (k : Nat) :
    point f g s k =
      pairs s (fun a b => if a.length + b.length = k then f a * g b else 0) := by
  let term := fun i (a : Mask) =>
    if a.length = i then zeta g s (k - i) * f a else 0
  have expand : ∀ i, zeta f s i * zeta g s (k - i) = total (masks s) (term i) := by
    intro i
    unfold zeta
    rw [mul_comm, mul_total]
    apply total_congr
    intro a _
    unfold term
    split
    · rfl
    · exact mul_zero _
  unfold point pairs
  simp only [expand]
  rw [sum_swap _ _ term]
  apply total_congr
  intro a _
  unfold term
  rw [sum_one_index _ List.nodup_range a.length
    (fun i => zeta g s (k - i) * f a)]
  simp only [List.mem_range]
  split
  next ha =>
    rw [mul_comm, zeta, mul_total]
    apply total_congr
    intro b _
    by_cases h : a.length + b.length = k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), mul_zero]
  next ha =>
    refine (sum_zero (R := R) (masks s)).symm.trans ?_
    apply total_congr
    intro b _
    exact (if_neg (by omega : ¬a.length + b.length = k)).symm

/-- In characteristic two the second subset sum is the inversion step. -/
def inverted (s : Mask) (F : Mask → Mask → R) : R :=
  total (masks s) (fun u => pairs u F)

/-- For a new coordinate, the pair omitting it twice occurs twice. The
three surviving branches together impose union equal to the output mask. -/
theorem inverted_cons (ct : ∀ a : R, a + a = 0)
    (x : Nat) (s : Mask) (F : Mask → Mask → R) :
    inverted (x :: s) F =
      inverted s (fun a b => F a (x :: b)) +
      inverted s (fun a b => F (x :: a) b) +
      inverted s (fun a b => F (x :: a) (x :: b)) := by
  unfold inverted pairs
  simp only [sum_masks, sum_add]
  rw [← add_assoc, ← add_assoc, ← add_assoc, ct, add_comm 0, add_zero]
  rw [add_comm _ (total (masks s) fun u => total (masks u) fun a =>
    total (masks u) fun b => F a (x :: b))]

/-- No covering pair has combined size smaller than the mask. -/
theorem inverted_zero (ct : ∀ a : R, a + a = 0)
    (s : Mask) (F : Mask → Mask → R)
    (h : ∀ a b, s.length ≤ a.length + b.length → F a b = 0) :
    inverted s F = 0 := by
  induction s generalizing F with
  | nil => simp [inverted, pairs, total, masks, h [] [] (by simp), add_zero]
  | cons x s ih =>
    rw [inverted_cons ct]
    have hx : ∀ a b : Mask, s.length ≤ a.length + b.length →
        F a (x :: b) = 0 := fun a b hab => h _ _ (by simp; omega)
    have hy : ∀ a b : Mask, s.length ≤ a.length + b.length →
        F (x :: a) b = 0 := fun a b hab => h _ _ (by simp; omega)
    have hz : ∀ a b : Mask, s.length ≤ a.length + b.length →
        F (x :: a) (x :: b) = 0 := fun a b hab => h _ _ (by simp; omega)
    rw [ih _ hx, ih _ hy, ih _ hz, add_zero, add_zero]

/-- Assign each output coordinate to exactly one factor. -/
def splits : Mask → (Mask → Mask → R) → R
  | [], F => F [] []
  | x :: s, F =>
    splits s (fun a b => F a (x :: b)) + splits s (fun a b => F (x :: a) b)

/-- Matching the combined rank rules out the branch taking x on both sides. -/
theorem select_rank (ct : ∀ a : R, a + a = 0)
    (s : Mask) (F : Mask → Mask → R) :
    inverted s (fun a b => if a.length + b.length = s.length then F a b else 0) =
      splits s F := by
  induction s generalizing F with
  | nil => simp [inverted, pairs, total, masks, splits, add_zero]
  | cons x s ih =>
    rw [inverted_cons ct, splits, ← ih, ← ih]
    have overlap : inverted s (fun a b =>
        if (x :: a).length + (x :: b).length = (x :: s).length
        then F (x :: a) (x :: b) else 0) = 0 := by
      apply inverted_zero ct
      intro a b hab
      exact if_neg (by simp only [List.length_cons]; omega)
    rw [overlap, add_zero]
    simp only [List.length_cons, Nat.succ_add, Nat.add_succ, Nat.succ.injEq]

/-- Complement within s in the original coordinate order. -/
def complement (s a : Mask) : Mask := s.filter (fun x => decide (x ∉ a))

private theorem complement_tail (s a : Mask) (x : Nat) (fresh : x ∉ s) :
    complement s (x :: a) = complement s a := by
  induction s with
  | nil => rfl
  | cons y s ih =>
    have hxy : y ≠ x := by intro h; apply fresh; simp [h]
    have hxs : x ∉ s := fun h => fresh (List.mem_cons_of_mem _ h)
    unfold complement at ih ⊢
    rw [List.filter_cons, List.filter_cons, ih hxs]
    simp only [List.mem_cons, hxy, false_or]

theorem splits_eq {s : Mask} (nd : s.Nodup) (F : Mask → Mask → R) :
    splits s F = total (masks s) (fun a => F a (complement s a)) := by
  induction s generalizing F with
  | nil => simp [masks, total, complement, splits, add_zero]
  | cons x s ih =>
    obtain ⟨hx, hs⟩ := List.nodup_cons.mp nd
    rw [splits, sum_masks, ih hs, ih hs]
    congr 1
    · apply total_congr
      intro a ha
      have hxa : x ∉ a := fun h => hx (mask_subset ha h)
      simp [complement, hxa]
    · apply total_congr
      intro a _
      have h : complement (x :: s) (x :: a) = complement s (x :: a) := by
        simp [complement]
      rw [h, complement_tail s a x hx]

/-- One output of the ranked algorithm. -/
def ranked (f g : Mask → R) (s : Mask) : R :=
  total (masks s) (fun u => point f g u s.length)

/-- The coefficient of the product in the square-zero monomial basis. -/
def convolution (f g : Mask → R) (s : Mask) : R :=
  total (masks s) (fun a => f a * g (complement s a))

/-- In characteristic two, the ranked transform, pointwise rank product,
second subset transform and diagonal extraction give subset convolution. -/
theorem ranked_eq_convolution (ct : ∀ x : R, x + x = 0)
    (f g : Mask → R) (s : Mask) (nd : s.Nodup) :
    ranked f g s = convolution f g s := by
  unfold ranked convolution
  simp only [point_eq]
  exact (select_rank ct s (fun a b => f a * g b)).trans (splits_eq nd _)

end DualColoring.Convolution
