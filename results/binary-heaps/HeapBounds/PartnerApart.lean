import HeapBounds.PartnerWeighted

/-!
# Other decisions under the same resampling

The local transcript on one matched pair fixes the allocation
and all ordinary codes. A second, disjoint pair then has identical
physical labels and ranks, preserving its actual comparison count.
-/
namespace HeapBounds.HeldSites.Calendar
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Inventory HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Inventory.Lower.Fifteen.Allocation HeapBounds.HeldVisit
open HeapBounds.HeldVisit.Posterior.Exact.Twin31 (Input)
open HeapBounds.HeldVisit.Posterior.Exact.Transfer31 (Balanced order)
open scoped Classical
noncomputable section

open Lower (compress)
open Finset

variable {k : ℕ} {s t : Sample k} {p q : Slot k} {d : Bool}

structure Apart (p q : Slot k) : Prop where
  ll : p.i ≠ q.i
  lr : p.i ≠ q.j
  rl : p.j ≠ q.i
  rr : p.j ≠ q.j
  top : p.y ≠ q.y

theorem Apart.separate (a : Apart p q) (s : Sample k) (u v : Fin 31) :
    p.site s u ≠ q.site s v := by
  intro eq
  have f : p.site s u ∈ Set.range (p.site s) := ⟨u,rfl⟩
  have g : p.site s u ∈ Set.range (q.site s) := ⟨v,eq.symm⟩
  rcases place_mem f with b|⟨i,b⟩|⟨j,b⟩ <;> rcases place_mem g with c|⟨l,c⟩|⟨r,c⟩
  · have h : 2^k/32 + p.y - 1 = 2^k/32 + q.y - 1 := congrArg Fin.val (b.symm.trans c)
    have := p.last
    exact a.top (by omega)
  · exact last_distinct s q.left p.last l (b.symm.trans c.symm)
  · exact last_distinct s q.right p.last r (b.symm.trans c.symm)
  · exact last_distinct s p.left q.last i (c.symm.trans b.symm)
  · exact pair_disjoint s p.left q.left a.ll i l (b.trans c.symm)
  · exact pair_disjoint s p.left q.right a.lr i r (b.trans c.symm)
  · exact last_distinct s p.right q.last j (c.symm.trans b.symm)
  · exact pair_disjoint s p.right q.left a.rl j l (b.trans c.symm)
  · exact pair_disjoint s p.right q.right a.rr j r (b.trans c.symm)

theorem Apart.outside (a : Apart p q) (same : Exterior p s t) (v : Fin 31) :
    s (q.site s v) = t (q.site s v) := by
  apply same
  rintro ⟨u,eq⟩
  exact a.separate s u v eq

theorem Apart.fixed (a : Apart p q) (same : Exterior p s t) (m : Recorded p s t d) :
    q.ranks s = q.ranks t := by
  rw [Slot.ranks,Slot.ranks,← (schedule same m).places q]
  apply Lower.compress_unique
  intro x y
  rw [Lower.compress_le,a.outside same x,a.outside same y]

def BalancedTest (F : Bool → Ranks 31 → ℝ) :=
  ∀ d, Balanced (observed d) (F d)

abbrev Choice (k : ℕ) := Option (Slot k × Bool)
abbrev Branch (k : ℕ) := Sample k → Choice k

def sample (a : Branch k) (F : Bool → Ranks 31 → ℝ) (s : Sample k) :=
  match a s with
  | none => 0
  | some (p,d) => F d (p.ranks s)

structure Predictable (a : Branch k) : Prop where
  enabled : ∀ s p d, a s = some (p,d) → p.enabled d s
  stable : ∀ s t, SameBook s t → a s = a t

def Separate (a b : Branch k) : Prop :=
  ∀ s p q d u, a s = some (p,d) → b s = some (q,u) → Apart p q

variable {a b : Branch k}

theorem stable_choice (A : Predictable a) (B : Predictable b) (ab : Separate a b)
    (hit : a s = some (p,d)) (outside : Exterior p s t) (m : Recorded p s t d)
    (G : Bool → Ranks 31 → ℝ) :
    a t = some (p,d) ∧ sample b G s = sample b G t := by
  have book' := book outside m (A.enabled _ _ _ hit)
  refine ⟨(A.stable s t book').symm.trans hit,?_⟩
  unfold sample
  rw [← B.stable s t book']
  cases h : b s with
  | none => rfl
  | some c =>
    obtain ⟨q,u⟩ := c
    exact congrArg (G u) ((ab s p q d u hit h).fixed outside m)

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.Apart.separate
#print axioms HeapBounds.HeldSites.Calendar.Apart.fixed
#print axioms HeapBounds.HeldSites.Calendar.stable_choice
