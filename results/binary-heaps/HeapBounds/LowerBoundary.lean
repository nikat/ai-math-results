import HeapBounds.LowerStep
import HeapBounds.LowerTripleLaw

/-! At the 63-key boundary the deferred return is resolved in
place. All later calls therefore have an empty pending type. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false


open Forest
namespace Device
variable {n v h p : ℕ} {a : Level n v h p} {M : Device a} {d : M.Program}
open Layout (Fork)

def sealed (M : Device a) : Layout a.sealBoundary where
  K := M.l.K
  O := M.l.O
  known := M.l.known
  other := M.l.other
  rest := M.l.rest
  bare := M.l.bare
  ksize := M.l.ksize
  osize := M.l.osize

theorem closed (a : Level n v h p) : IsEmpty a.sealBoundary.Pending := ⟨fun x => Empty.elim x⟩

def settle (M : Device a) (d : M.Program) (w : M.l.Group → Prog) : M.Out → Prog
  | .inl g => w g
  | .inr g => M.close d true g w

def driver (M : Device a) (d : M.Program) : M.sealed.Driver where
  fill := d.fill true
  plain := fun x r z u w => d.plain true x r z u (M.settle d w)

theorem Valid.seal (q : M.Valid d) : M.sealed.Sound (closed a) (M.driver d) := by
  refine ⟨q.upper true,?_,?_,?_⟩
  · intro t c x s k u w f hs ok
    exact q.lower true t c x s k u w f hs
      (by rintro (⟨y,k⟩|j); exact ok (.inl (y,k)); exact ok (.inr j))
  · intro t c x r z u w f hr hx ok
    exact q.high true t c x r z u (M.settle d w) f hr hx
      (by rintro (⟨y,k⟩|j); exact ok (.inl (y,k)); exact ok (.inr j))
  intro t c x r z u w f hr ok
  have ok' : M.l.onGroup t c w f := by
    rintro ⟨s,⟨j,k⟩|z⟩
    · exact ok (s,.inl (j,k))
    · exact ok (s,.inr z)
  let y : a.S ⊕ a.Pending → ℝ := fun k => (a.resolve k).price f
  have h : M.onOut t c (M.settle d w) y := by
    rintro (g|g)
    · apply (ok' g).change
      change _ = (0:ℝ) + f (M.l.mark g.2)
      rw [zero_add]
    · exact q.closing true t c g w f ok'
  apply (q.descend true t c x r z u _ y hr h).change
  change _ = ((a.L true (M.l.other z)).bind a.resolve).price f
  exact (Step.bind_price _ _ _).symm

end Device

end
end HeapBounds.Upper
