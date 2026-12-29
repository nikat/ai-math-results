import HeapBounds.PartnerBijection

/-!
# Exact requests for held, mixed and aligned pairs

A fixed request uses two rows. Its first colour is absent precisely
when that row is held, while its second row always carries a code.
-/
namespace HeapBounds.HeldSites.Calendar
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Inventory HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Inventory.Lower.Fifteen.Allocation HeapBounds.HeldVisit
open HeapBounds.HeldVisit.Posterior.Exact.Twin31 (Input)
open HeapBounds.HeldVisit.Posterior.Exact.Transfer31 (Balanced order)
open scoped Classical
noncomputable section

open Finset
open HeapBounds.Inventory.Lower (Raw norm units aligned capHeld held)
open HeapBounds.Inventory.Lower.Sorting.Runs
open HeapBounds.Inventory.Lower.Fifteen.Allocation.Partners
open HeapBounds.Truncation.Concrete.Boundary

namespace Matching

structure Amounts where
  h : ℕ → ℕ
  m : ℕ
  w : ℕ → ℕ
  r : ℕ

abbrev Copies (n : ℕ → ℕ) := Σ j : Fin 35, Fin (n j)
abbrev Amounts.Fixed (b : Amounts) := Copies b.h ⊕ Fin b.m ⊕ Copies b.w
abbrev Amounts.Jobs (b : Amounts) := b.Fixed ⊕ Fin b.r

variable (b : Amounts)

def Amounts.colors : b.Fixed → Option ℕ × ℕ
  | .inl ⟨j,_⟩ => (none,j.val)
  | .inr (.inl _) => (some 13,18)
  | .inr (.inr ⟨j,_⟩) => (some j.val,j.val)

def Amounts.need (u : b.Fixed × Bool) :=
  if u.2 then some (b.colors u.1).2 else (b.colors u.1).1

def tariff (x : Option ℕ × ℕ) : Contract :=
  match x.1 with
  | none => Paid.charged x.2
  | some c => Paid.pair c x.2

theorem copy_sum {α : Type} [AddCommMonoid α] (n : ℕ → ℕ) (g : ℕ → α) :
    (∑ x : Copies n, g x.1.val) = ∑ j ∈ range 35, n j • g j := by
  rw [Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => n j • g j)]

theorem fixed_sum {α : Type} [AddCommMonoid α] (g : Option ℕ × ℕ → α) :
    (∑ x : b.Fixed, g (b.colors x)) =
      (∑ j ∈ range 35, b.h j • g (none,j)) +
      (b.m • g (some 13,18) + ∑ j ∈ range 35, b.w j • g (some j,j)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  rw [← copy_sum b.h (fun j => g (none,j)),← copy_sum b.w (fun j => g (some j,j))]
  simp only [Amounts.colors,sum_const,card_univ,Fintype.card_fin]

theorem size (n : ℕ → ℕ) : Fintype.card (Copies n) = ∑ j ∈ range 35, n j := by
  simpa [nsmul_eq_mul] using copy_sum n (fun _ => (1:ℕ))

theorem total (z : Option ℕ) :
    frequency b.need z =
     (∑ j ∈ range 35, b.h j *
        ((if (some j : Option ℕ) = z then 1 else 0) + (if none = z then 1 else 0))) +
     (b.m * ((if some 18 = z then 1 else 0) + (if some 13 = z then 1 else 0)) +
       ∑ j ∈ range 35, b.w j *
        ((if some j = z then 1 else 0) + (if some j = z then 1 else 0))) := by
  rw [frequency,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Amounts.need,ite_true,Bool.false_eq_true,ite_false]
  simpa only [nsmul_eq_mul,Nat.cast_id] using fixed_sum b (fun x =>
    (if some x.2 = z then (1:ℕ) else 0) + (if x.1 = z then 1 else 0))

theorem reserved : frequency b.need none = ∑ j ∈ range 35, b.h j := by
  simp [total]

theorem ready (j : ℕ) :
    frequency b.need (some j) = if j < 35 then
      b.h j + (if j = 13 then b.m else 0) + (if j = 18 then b.m else 0) + 2*b.w j
      else 0 := by
  simp only [total,Option.some.injEq,reduceCtorEq,ite_false,add_zero]
  simp only [mul_ite,mul_one,mul_zero,mul_add,sum_add_distrib,sum_ite_eq',mem_range]
  split_ifs <;> omega

end Matching

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.Matching.fixed_sum
#print axioms HeapBounds.HeldSites.Calendar.Matching.ready
