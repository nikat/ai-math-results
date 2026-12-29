import HeapBounds.PosteriorRace

/-! Costed comparison trees retain a pointwise output invariant
alongside their exact mean over the specified original permutations. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false


structure Target where
  n : ℕ
  accept : Ranks n → Tree → Prop

namespace Target
open Forest

def correct (d : Target) (σ : Ranks d.n) (p : Prog) :=
  d.accept σ (p.run (value σ)) ∧ p.Uses (value σ) (List.range d.n)

def cost (d : Target) (p : Prog) (σ : Ranks d.n) : ℝ := p.cost (value σ)

def Paid (d : Target) (t : Forest) (p : Prog) (b : ℝ) : Prop :=
  t.keys.Perm (List.range d.n) →
    (∀ σ ∈ ranks d.n t, d.correct σ p) ∧
    (∑ σ ∈ ranks d.n t, d.cost p σ) = (ranks d.n t).card * b

variable {d : Target} {t u : Forest} {p q : Prog} {x y : ℕ} {a b : ℝ}

theorem Paid.change (h : d.Paid t p a) (e : a = b) : d.Paid t p b := e ▸ h

theorem Paid.convert (h : d.Paid t p a) (e : Same t u) : d.Paid u p a := by
  intro lab
  have eq : ranks d.n u = ranks d.n t := by ext σ; rw [mem,mem,e.iff]
  rw [eq]
  exact h (e.perm.trans lab)

theorem Paid.add (h : d.Paid t p a) (c : ℝ)
    (ht : ∀ σ ∈ ranks d.n t, t.keys.Perm (List.range d.n) →
      d.correct σ p → d.correct σ q ∧ d.cost q σ = d.cost p σ + c) :
    d.Paid t q (a+c) := by
  intro lab
  obtain ⟨v,s⟩ := h lab
  refine ⟨fun σ hi => (ht σ hi lab (v σ hi)).1,?_⟩
  rw [Finset.sum_congr (s₂ := ranks d.n t) rfl (fun σ hi => (ht σ hi lab (v σ hi)).2)]
  rw [sum_add_distrib,s,sum_const,nsmul_eq_mul,mul_add]

theorem Paid.gt (h : d.Paid t p a) (hx : x ∈ t.keys) (hy : y ∈ t.keys)
    (win : ∀ v, t.holds v → v x > v y) (q : Prog) :
    d.Paid t (greater x y p q) (a+1) := by
  apply h.add 1
  intro σ hi lab ok
  have w := win _ (mem.mp hi)
  have lo : ¬ value σ y ≥ value σ x := not_le_of_gt w
  rw [correct,greater_run,ite_eq_left w,greater,Prog.Uses,ite_eq_right lo]
  refine ⟨⟨ok.1,lab.mem_iff.mp hy,lab.mem_iff.mp hx,ok.2⟩,?_⟩
  change ((greater x y p q).cost (value σ):ℝ) = (p.cost (value σ):ℝ) + 1
  rw [greater_cost,ite_eq_left w,Nat.cast_add,Nat.cast_one,add_comm]

theorem Paid.le (h : d.Paid t q a) (hx : x ∈ t.keys) (hy : y ∈ t.keys)
    (lose : ∀ v, t.holds v → v y > v x) (p : Prog) :
    d.Paid t (greater x y p q) (a+1) := by
  apply h.add 1
  intro σ hi lab ok
  have w := lose _ (mem.mp hi)
  have lo := not_lt_of_ge w.le
  rw [correct,greater_run,ite_eq_right lo,greater,Prog.Uses,ite_eq_left w.le]
  refine ⟨⟨ok.1,lab.mem_iff.mp hy,lab.mem_iff.mp hx,ok.2⟩,?_⟩
  change ((greater x y p q).cost (value σ):ℝ) = (q.cost (value σ):ℝ) + 1
  rw [greater_cost,ite_eq_right lo,Nat.cast_add,Nat.cast_one,add_comm]

theorem Paid.pure {o : Tree}
    (ok : ∀ σ ∈ ranks d.n t, t.keys.Perm (List.range d.n) → d.accept σ o) :
    d.Paid t (.pure o) 0 := by
  intro lab
  refine ⟨fun σ h => ⟨ok σ h lab,trivial⟩,?_⟩
  simp [cost,Prog.cost]

end Target

end
end HeapBounds.Upper
