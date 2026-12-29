import HeapBounds.UpperLabels

/-! The same labeled fill runs on each of the two possible slot
classes. It tests the old root only when the supplied label wins
the open group and the old root is present. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest
namespace Layout
variable {n v h p : ℕ} {a : Level n v h p} {l : Layout a}

variable {e : IsEmpty a.Pending} {d : l.Driver}

theorem Sound.known (q : l.Sound e d) (t : Target) (c : Ctx) (x r y : ℕ) (k : l.K)
    (u : l.Settle) (w : l.Group → Prog) (f : a.S → ℝ) (hr : c.Over r) (hx : c.Ahead x r)
    (ok : l.onState t c u f) :
    t.Paid (c.plug (top y (l.rest k))) (l.visit d x r (.inl (y,k)) u w)
      ((a.knownH true (l.known k)).price f) := by
  rw [visit]
  apply Target.Paid.change
    (q.upper t (c.above y) x y k _ _ (fun z => f (.inl z) + 1) (c.over _) ((hx.over hr).ahead y) ?_)
  · simp only [Level.knownH,Step.price,Step.tests,Step.pay,Step.map,Dist.map,
      Dist.add,Dist.const,Nat.cast_one]
    ring
  · intro z
    exact hx.yes (t:=.top y (l.rest z)) (ok (.inl (y,z))) _

theorem Sound.high_visit (q : l.Sound e d) : l.H (l.visit d) := by
  intro t c x r z u w f hr hx ok
  rcases z with ⟨y,k⟩|z
  · exact q.known t c x r y k u w f hr hx ok
  · exact q.high t c x r z u w f hr hx ok

theorem Sound.low_visit (q : l.Sound e d) : l.L e (l.visit d) := by
  intro t c x r z u w f hr ok
  rcases z with ⟨y,k⟩|z
  · have first : t.Paid (c.plug (top x (top y (l.rest k))))
        (l.visit d x r (.inl (y,k)) u w) ((a.knownH true (l.known k)).price f) := by
      rw [visit]
      apply Target.Paid.change
        (q.upper t ((c.above x).above y) x y k _ _ (fun z => f (.inl z)+1)
          ((c.above x).over _) ((c.over _).ahead y) ?_)
      · simp only [Level.knownH,Step.price,Step.tests,Step.pay,Step.map,Dist.map,
          Dist.add,Dist.const,Nat.cast_one]
        ring
      · intro z
        exact (hr.ahead x).no (t:=.top y (l.rest z)) (ok (x,.inl (y,z))) _
    have next : t.Paid (c.plug (top y (insert x (l.rest k))))
        (l.visit d x r (.inl (y,k)) u w) ((a.K true (l.known k)).price f) := by
      rw [visit]
      exact q.lower t (c.above y) x y k _ _ f (c.over _) (fun z => ok (y,z))
    apply (Target.slots (l.ksize k) first next).change
    change _ = (a.knownL true (l.known k)).price f
    rw [Level.knownL,Step.mix_price]
    rfl
  · exact q.descend t c x r z u w f hr ok

def vacant (l : Layout a) (d : l.Driver) (x y : ℕ) (k : l.K) (w : l.Group → Prog) :=
  d.fill x y k (fun z => w (x,.inl (y,z))) (fun z => w (y,z))

theorem Sound.vacancy (q : l.Sound e d) (t : Target) (c : Ctx) (x y : ℕ) (k : l.K)
    (w : l.Group → Prog) (f : a.S → ℝ) (ok : l.onGroup t c w f) :
    t.Paid (c.plug (insert x (top y (l.rest k)))) (l.vacant d x y k w)
      ((a.vacant true (l.known k)).price f) := by
  rw [Level.vacant,Step.mix_price,vacant]
  apply Target.slots (l.ksize k)
  · exact q.upper t ((c.above x).above y) x y k _ _ (fun z => f (.inl z))
      ((c.above x).over y) ((c.over x).ahead y) (fun z => ok (x,.inl (y,z)))
  · exact q.lower t (c.above y) x y k _ _ f (c.over y) (fun z => ok (y,z))

end Layout

end
end HeapBounds.Upper
