import HeapBounds.StageDraw

/-!
# Price combinators for the comparison tree

The price includes the continuation on the actual output. Cross-multiplied
expectations avoid positivity side conditions on intermediate events.
A retained property may concern all the unvisited labels. It holds even
after any local observation, so it can be passed down to each leaf.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete
open scoped Classical
noncomputable section
namespace Exact
open HeapBounds.OrdinaryFifteen (down7 put7)
open Encoding

abbrev Price := thirtyOne.S → ℝ

def Means (s : Sample) (q : Cmd Heap) (f : Price) (m : ℝ) : Prop :=
  ∀ g : Statistic, (∀ σ ∈ s, ∀ n o, Gives (value σ) q n o → g σ = (n:ℝ) + f o) →
    (∑ σ ∈ s, g σ) = s.card * m

namespace Means
variable {s : Sample} {q p : Cmd Heap} {x y : ℕ} {a b : ℝ} {f : Price}

theorem changePrice (r : Means s q f a) (e : a = b) : Means s q f b := e ▸ r

theorem ret (s : Sample) (w : Heap) (f : Price) :
    Means s (fun k => k w) f (f (read31 w)) := by
  intro g h
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro σ hs
  simpa using h _ hs _ _ (Gives.pure w rfl)

theorem shift (m : Means s q f a)
    (e : ∀ σ ∈ s, ∀ n o, Gives (value σ) q n o → Gives (value σ) p (n+1) o) :
    Means s p f (1 + a) := by
  intro g h
  have t := m (fun σ => g σ - 1) (by
    intro σ hs n o u
    rw [h _ hs _ _ (e σ hs n o u),Nat.cast_add,Nat.cast_one]
    ring)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at t
  linarith

theorem gt (e : ∀ σ ∈ s, value σ x > value σ y) (m : Means s q f a) :
    Means s (fun k => greater x y (q k) (p k)) f (1 + a) :=
  m.shift fun _ h _ _ t => t.gt (e _ h)

theorem le (e : ∀ σ ∈ s, ¬value σ x > value σ y) (m : Means s p f a) :
    Means s (fun k => greater x y (q k) (p k)) f (1 + a) :=
  m.shift fun _ h _ _ t => t.le (e _ h)

theorem ratios (c : Prob) (u : ((high s x y).card : ℝ) = s.card * c.val)
    (l : Means (high s x y) q f a) (r : Means (low s x y) q f b) :
    Means s q f (c.combine a b) := by
  intro g h
  have split : (∑ σ ∈ high s x y, g σ) + (∑ σ ∈ low s x y, g σ) = ∑ σ ∈ s, g σ :=
    sum_filter_add_sum_filter_not s (fun σ => value σ x > value σ y) _
  have v : ((high s x y).card : ℝ) + (low s x y).card = s.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := s) (fun σ => value σ x > value σ y)
  rw [← split,l _ (fun _ hσ => h _ (mem_filter.mp hσ).1),
    r _ (fun _ hσ => h _ (mem_filter.mp hσ).1),eq_sub_of_add_eq' v,u,Prob.combine]
  ring

theorem split {n : ℕ} (hn : 0 < n) (u : n * (high s x y).card = s.card)
    (l : Means (high s x y) q f a) (r : Means (low s x y) q f b) :
    Means s q f ((Prob.reciprocal n).combine a b) := by
  refine ratios _ ?_ l r
  rw [← u,Nat.cast_mul,Prob.reciprocal]
  field_simp

theorem both (x y : ℕ) (l : Means (high s x y) q f a) (r : Means (low s x y) q f a) :
    Means s q f a := by
  intro g h
  have split : (∑ σ ∈ high s x y, g σ) + (∑ σ ∈ low s x y, g σ) = ∑ σ ∈ s, g σ :=
    sum_filter_add_sum_filter_not s (fun σ => value σ x > value σ y) _
  have v : (high s x y).card + (low s x y).card = s.card :=
    card_filter_add_card_filter_not (s := s) (fun σ => value σ x > value σ y)
  rw [← split,l _ (fun _ hσ => h _ (mem_filter.mp hσ).1),
    r _ (fun _ hσ => h _ (mem_filter.mp hσ).1),← add_mul,← Nat.cast_add,v]

theorem branch {n : ℕ} (hn : 0 < n) (u : n * (high s x y).card = s.card)
    (l : Means (high s x y) q f a) (r : Means (low s x y) p f b) :
    Means s (fun k => greater x y (q k) (p k)) f (1 + (Prob.reciprocal n).combine a b) :=
  (split hn u (gt (fun _ h => (mem_filter.mp h).2) l)
    (le (fun _ h => (mem_filter.mp h).2) r)).changePrice (by unfold Prob.combine; ring)

theorem observed {i : Inventory31} (lab : i.labels.Perm (List.range 31)) (ne : s.Nonempty)
    (b : Bound (q finish)) (m : Means s q f a)
    (actual : ∀ σ ∈ s, ∃ l, Executes q (value σ) l (actualRun lab σ).output) :
    (Posterior.observed lab s b).price f = a := by
  rw [observed_price lab ne,avg]
  have pos : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ne).ne'
  rw [m _ ?_]
  · field_simp
  intro σ hs n o g
  obtain ⟨_,p⟩ := actual σ hs
  simp only [rate,marked,g.cost,Gives.same p g]

end Means

def Keeps (s : Sample) (l : Word) (R : Sample → Prop) :=
  ∀ (Q : Condition) [DecidablePred fun σ : Ranks 31 => Q (value σ)], LocalTo l Q → R (s.filter fun σ => Q (value σ))

namespace Keeps
variable {s : Sample} {l r : Word} {P : Condition} {R : Sample → Prop} {x y : ℕ}

theorem now (d : Keeps s l R) : R s := by
  simpa using d (fun _ => True) (fun _ _ _ => Iff.rfl)

theorem sub (d : Keeps s l R) (a : r ⊆ l) : Keeps s r R :=
  fun _ _ b => d _ (b.sub a)

theorem win (d : Keeps s l R) (a : x ∈ l) (b : y ∈ l) :
    Keeps (high s x y) l R := by
  intro Q _ t
  rw [high,filter_filter]
  exact d (fun v => v x > v y ∧ Q v) (fun _ _ e => and_congr (e _ a _ b) (t e))

theorem lose (d : Keeps s l R) (a : x ∈ l) (b : y ∈ l) :
    Keeps (low s x y) l R := by
  intro Q _ t
  rw [low,filter_filter]
  exact d (fun v => ¬v x > v y ∧ Q v) (fun _ _ e => and_congr (not_congr (e _ a _ b)) (t e))

theorem trivial (s : Sample) (l : Word) : Keeps s l (fun _ => True) := fun _ _ _ => True.intro

end Keeps
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Means.branch
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Means.observed
