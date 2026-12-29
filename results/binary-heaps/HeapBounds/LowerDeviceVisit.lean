import HeapBounds.LowerDevice

/-! Calls to a known child share the open fill. Only regular outputs
can occur in that branch, including when delayed visits are enabled. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest
variable {n v h p : ℕ} {a : Level n v h p}
namespace Device
variable {b : Device a}

variable {d : b.Program} (q : b.Valid d) (i : Bool) (t : Target) (c : Ctx) (x r : ℕ)
    (z : b.l.S) (u : b.l.Settle) (w : b.Out → Prog)
include q

theorem Valid.high_visit (f : a.S → ℝ)
    (hr : c.Over r) (hx : c.Ahead x r) (ok : b.l.onState t c u f) :
    t.Paid (c.plug (b.l.body z)) (b.visit d i x r z u w) ((a.high i (b.l.mark z)).price f) := by
  rcases z with ⟨y,k⟩|j
  · change t.Paid (c.plug (top y (b.l.rest k))) (b.visit d i x r (.inl (y,k)) u w)
      ((a.knownH i (b.l.known k)).price f)
    rw [visit]
    apply Target.Paid.change (q.upper i t (c.above y) x y k _ _ (fun z => f (.inl z) + 1)
      (c.over _) ((hx.over hr).ahead y) ?_)
    · simp only [Level.knownH,Step.price,Step.tests,Step.pay,Step.map,Dist.map,
        Dist.add,Dist.const,Nat.cast_one]
      ring
    · intro z
      exact hx.yes (t:=.top y (b.l.rest z)) (ok (.inl (y,z))) _
  · exact q.high i t c x r j u w f hr hx ok

theorem Valid.low_visit (f : a.S ⊕ a.Pending → ℝ) (hr : c.Over r) (ok : b.onOut t c w f) :
    t.Paid (c.plug (insert x (b.l.body z))) (b.visit d i x r z u w)
      ((a.low i (b.l.mark z)).price f) := by
  rcases z with ⟨y,k⟩|j
  · let F (z : a.S) := f (.inl z)
    have first : t.Paid (c.plug (top x (top y (b.l.rest k))))
        (b.visit d i x r (.inl (y,k)) u w) ((a.knownH i (b.l.known k)).price F) := by
      rw [visit]
      apply Target.Paid.change
        (q.upper i t ((c.above x).above y) x y k _ _ (fun z => F (.inl z)+1)
          ((c.above x).over _) ((c.over _).ahead y) ?_)
      · simp only [Level.knownH,Step.price,Step.tests,Step.pay,Step.map,Dist.map,
          Dist.add,Dist.const,Nat.cast_one]
        ring
      · intro z
        exact (hr.ahead x).no (t:=.top y (b.l.rest z)) (ok (.inl (x,.inl (y,z)))) _
    have next : t.Paid (c.plug (top y (insert x (b.l.rest k))))
        (b.visit d i x r (.inl (y,k)) u w) ((a.K i (b.l.known k)).price F) := by
      rw [visit]
      exact q.lower i t (c.above y) x y k _ _ F (c.over _) (fun z => ok (.inl (y,z)))
    apply (Target.slots (b.l.ksize k) first next).change
    change _ = (a.knownL i (b.l.known k)).price F
    rw [Level.knownL,Step.mix_price]
    rfl
  · exact q.descend i t c x r j u w f hr ok

omit q in
def close (b : Device a) (d : b.Program) (i : Bool) (g : b.Issue) (u : b.l.Group → Prog) :=
  d.refill i g.1 g.2.1 g.2.2 (fun z => u (b.raised g.1 g.2.1 z)) (fun z => u (g.2.1,z))

theorem Valid.closing (g : b.Issue) (w : b.l.Group → Prog) (f : a.S → ℝ)
    (ok : b.l.onGroup t c w f) :
    t.Paid (c.plug (b.loose g)) (b.close d i g w) ((a.clear i (b.pending g.2.2)).price f) := by
  rw [close]
  apply Target.Paid.change (q.clear i t c _ _ _ _ _ f 0 ?_ (fun z => ok (g.2.1,z)))
  · ring
  · intro z
    rw [add_zero]
    exact ok (b.raised g.1 g.2.1 z)

end Device

end
end HeapBounds.Upper
