import HeapBounds.PhysicalWitness

/-! A continuation price valid for every target forces exact posterior sets on each attained labelled output. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 12000
set_option Elab.async false

variable {α β ι : Type} {n : ℕ}

namespace Flow
variable (a : Flow α β)

theorem reached (lab : a.before.keys.Perm (List.range n))
    {σ : Ranks n} (h : σ ∈ ranks n a.before) {z : β} (e : a.get (value σ) = z) :
    (a.after z).keys.Perm (List.range n) ∧ σ ∈ ranks n (a.after z) := by
  let t : Target := ⟨n,fun τ u => u = .nil →
    (a.after z).keys.Perm (List.range n) ∧ τ ∈ ranks n (a.after z)⟩
  let w := fun y => Prog.pure (if y = z then Tree.nil else Tree.node 0 .nil .nil)
  have ok (y : β) : t.Paid (a.after y) (w y) 0 := by
    apply Target.Paid.pure
    intro τ m p
    change (if y = z then Tree.nil else Tree.node 0 .nil .nil) = Tree.nil → _
    by_cases q : y = z
    · subst y
      exact fun _ => ⟨p,m⟩
    · simp [q]
  have u := ((a.ok t w (fun _ => 0) ok lab).1 σ h).1
  apply u
  rw [(a.path (value σ)).run]
  change (w (a.get (value σ))).run (value σ) = Tree.nil
  simp only [e,w,ite_true,Prog.run]

theorem bill_test (lab : a.before.keys.Perm (List.range n)) (w : β → Prog) (m : ℝ)
    (ok : ∀ y, (acceptAll n).Paid (a.after y) (w y) m) :
    (∑ σ ∈ ranks n a.before, ((w (a.get (value σ))).cost (value σ):ℝ)) =
      ∑ _ ∈ ranks n a.before, m := by
  have e := (a.ok (acceptAll n) w (fun _ => m) ok lab).2
  change (∑ σ ∈ ranks n a.before, ((a.code w).cost (value σ):ℝ)) =
    (ranks n a.before).card * (a.fee + a.law.eval (fun _ => m)) at e
  simp only [Path.cost (a.path _),Nat.cast_add,sum_add_distrib,a.cost_sum lab,
    Dist.const,mul_add] at e
  rw [sum_const,nsmul_eq_mul]
  exact add_left_cancel e

theorem fibre (hn : 0 < n) (lab : a.before.keys.Perm (List.range n))
    {σ : Ranks n} (h : σ ∈ ranks n a.before) {z : β} (e : a.get (value σ) = z) :
    (a.after z).keys.Perm (List.range n) ∧
    (ranks n a.before).filter (fun τ => a.get (value τ) = z) = ranks n (a.after z) := by
  refine ⟨(a.reached lab h e).1,?_⟩
  ext τ
  constructor
  · intro y
    exact (a.reached lab (mem_filter.mp y).1 (mem_filter.mp y).2).2
  intro ht
  by_contra ne
  let w (y : β) := if y = z then witness τ (ranks n (a.after z)).card
    else idle ((queries n).length + 1)
  let m : ℝ := (queries n).length + 1
  have ok (y : β) : (acceptAll n).Paid (a.after y) (w y) m := by
    by_cases q : y = z
    · subst y; rw [show w z = witness τ (ranks n (a.after z)).card by simp [w]]
      exact witness_paid hn ht
    · rw [show w y = idle ((queries n).length + 1) by simp [w,q]]
      exact idle_paid hn _
  have strict (u : Ranks n) (hu : u ∈ ranks n a.before) (r : a.get (value u) = z) :
      ((w (a.get (value u))).cost (value u):ℝ) < m := by
    have q : u ≠ τ := fun g => ne (g ▸ mem_filter.mpr ⟨hu,r⟩)
    simp [w,r,(witness_eval hn u τ _).2,q,m]
  have under (u : Ranks n) (hu : u ∈ ranks n a.before) :
      ((w (a.get (value u))).cost (value u):ℝ) ≤ m := by
    by_cases r : a.get (value u) = z
    · exact (strict _ hu r).le
    · simp [w,r,(idle_eval hn u _).2,m]
  exact (sum_lt_sum under ⟨σ,h,strict σ h e⟩).ne (a.bill_test lab w m ok)

end Flow

end
end HeapBounds.Upper

#print axioms HeapBounds.Upper.Flow.fibre
