import MSSC.FuseInput

/-! Reindex a tensor sum before projecting the donor addresses.
The permutation on full records keeps every occurrence of repeated labels. -/
namespace MSSC.RAM.Flow.DonorK
open Kron FuseK

variable {α β γ : Type} {p q s n b d : Nat}

private theorem sum_pairs (xs : List α) (ys : List β) (f : α × β → Int) :
    (xs.map fun x => (ys.map fun y => f (x,y)).sum).sum =
      ((xs.flatMap fun x => ys.map (Prod.mk x)).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_map]
    rfl

private theorem sum_valid (xs : List α) (valid : α → Bool) (f : α → Int) :
    (xs.map fun x => if valid x then f x else 0).sum =
      ((xs.filter valid).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.filter_cons,ih]
    cases h : valid x <;> simp

private theorem sum_count (cs : List γ) (hit : γ → Bool) :
    (cs.map fun c => if hit c then (1 : Int) else 0).sum = ↑(cs.countP hit) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons,List.sum_cons,List.countP_cons,ih]
    cases h : hit c <;> simp <;> omega

private theorem perm_sum {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

def coeff (T : Tensor3 p q s) (z : Word s n) (o : Word (2^b) d)
    (x : Raw p n b d) (y : Raw q n b d) : Int :=
  if suffixDisjoint x.2.1 y.2.1 o then Tensor.product n (fun i => T (x.1 i) (y.1 i) (z i)) else 0

variable {xs : List α} {ys : List β} {cs : List γ}
  {valid : α × β → Bool} {toPair : γ → α × β}

theorem rawSum_pairs (Q : Nat) (T : Tensor3 p q s)
    (X : α → Raw p n b d) (Y : β → Raw q n b d)
    (z : Word s n) (o : Word (2^b) d) (target : Int)
    (perm : ((xs.flatMap fun x => ys.map (Prod.mk x)).filter valid).Perm (cs.map toPair))
    (coeff_eq : ∀ x ∈ xs, ∀ y ∈ ys, coeff T z o (X x) (Y y) = if valid (x,y) then 1 else 0) :
    rawSum Q T (xs.map X) (ys.map Y) z o target =
      (cs.map fun c =>
        if ExactFilter.hit Q ((X (toPair c).1).2.2.1 + (Y (toPair c).2).2.2.1 - target)
        then (X (toPair c).1).2.2.2 * (Y (toPair c).2).2.2.2 else 0).sum := by
  let f : α × β → Int := fun t =>
    if ExactFilter.hit Q ((X t.1).2.2.1+(Y t.2).2.2.1-target)
    then (X t.1).2.2.2 * (Y t.2).2.2.2 else 0
  calc
    _ = (xs.map fun x => (ys.map fun y => if valid (x,y) then f (x,y) else 0).sum).sum := by
      simp only [rawSum,List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      apply congrArg List.sum
      apply List.map_congr_left
      intro y hy
      have eq := coeff_eq x hx y hy
      unfold coeff at eq
      by_cases disj : suffixDisjoint (X x).2.1 (Y y).2.1 o <;>
        cases v : valid (x,y) <;>
        simp [disj,v,f] at eq ⊢ <;> simp [eq]
    _ = (((xs.flatMap fun x => ys.map (Prod.mk x)).filter valid).map f).sum := by
      rw [← sum_valid, ← sum_pairs]
    _ = _ := by rw [perm_sum (perm.map f),List.map_map]; rfl

theorem rawSum_eq (Q : Nat) (T : Tensor3 p q s)
    (X : α → Raw p n b d) (Y : β → Raw q n b d)
    (z : Word s n) (o : Word (2^b) d) (target : Int) {hit : γ → Bool}
    (perm : ((xs.flatMap fun x => ys.map (Prod.mk x)).filter valid).Perm (cs.map toPair))
    (coeff_eq : ∀ x ∈ xs, ∀ y ∈ ys, coeff T z o (X x) (Y y) = if valid (x,y) then 1 else 0)
    (unitX : ∀ x ∈ xs, (X x).2.2.2 = 1)
    (unitY : ∀ y ∈ ys, (Y y).2.2.2 = 1)
    (hits : ∀ c ∈ cs, ExactFilter.hit Q
      ((X (toPair c).1).2.2.1 + (Y (toPair c).2).2.2.1 - target) = hit c) :
    rawSum Q T (xs.map X) (ys.map Y) z o target = ↑(cs.countP hit) := by
  rw [rawSum_pairs Q T X Y z o target perm coeff_eq,← sum_count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  have xy := (List.mem_filter.mp (perm.mem_iff.mpr (List.mem_map_of_mem (f:=toPair) hc))).1
  obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp xy
  obtain ⟨y,hy,e⟩ := List.mem_map.mp m
  have left : (toPair c).1 ∈ xs := by rw [←e]; exact hx
  have right : (toPair c).2 ∈ ys := by rw [←e]; exact hy
  simp only [hits _ hc,unitX _ left,unitY _ right,Int.one_mul]

end MSSC.RAM.Flow.DonorK
