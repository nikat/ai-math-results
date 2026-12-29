import HeapBounds.LowerTriple

/-! Three-label posterior calculations with and without the delayed
leaf comparison. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false


open Forest
namespace Base

theorem ordered {t : Target} {c : Ctx} {x p j : ℕ} {w : Prog} {a : ℝ}
    (h : t.Paid (c.plug (insert x (single j))) w a) (hp : c.Over p) (z : Prog) :
    t.Paid (c.plug (insert x (single j))) (greater x p z w) (a+1) := by
  have e : x ∈ (insert x (single j)).keys := by simp [Forest.insert,Forest.single,keys]
  exact h.le (c.subset _ e) (hp _).1 (fun _ u => (hp _).2 _ u _ e) _

theorem delay_low (t : Target) (c : Ctx) (x r p j : ℕ) (u : model.l.Settle)
    (w : model.Out → Prog) (f : triple.S ⊕ triple.Pending → ℝ) (hr : c.Over r)
    (ok : model.onOut t c w f) :
    t.Paid (c.plug (insert x (pair (single p) (single j)))) (delay x r p j u w)
      (3/2 + f (.inr ())) := by
  have eq : Same (insert j (race x p empty empty)) (insert x (pair (single p) (single j))) :=
    (comm _ _).trans (assoc _ _ _)
  let C := c.snd (single j)
  have first : t.Paid (C.plug (win x p empty empty))
      (greater x r (u (.inr (p,j))) (w (.inr (j,x,p)))) (f (.inr ()) + 1) := by
    apply Target.Paid.convert _ ((afterWin x p empty).symm.lift C)
    exact ((hr.snd _).ahead x).no (t:=single p) (ok (.inr (j,x,p))) _
  have next : t.Paid (C.plug (win p x empty empty)) (w (.inr (j,p,x))) (f (.inr ())) :=
    (ok (.inr (j,p,x))).convert ((afterWin p x empty).symm.lift C)
  apply ((Target.fair rfl first next).convert (eq.lift c)).change
  norm_num [Prob.half,Prob.combine,Prob.reciprocal]
  ring

theorem valid : model.Valid driver := by
  constructor
  · intro i t c x s k u w f hs hx ok
    apply (hx.yes (t:=single k) (ok k) (w (.inr (x,k)))).change
    change f () + 1 = 0 + (1:ℕ) + f ()
    simp [add_comm]
  · intro i t c x s k u w f hs ok
    apply (ordered (x:=x) (j:=k) (ok (.inr (x,k))) hs (u k)).change
    change f (.inr ()) + 1 = 0 + (1:ℕ) + f (.inr ())
    simp [add_comm]
  · intro i t c x r z u w f hr hx ok
    change ℕ × ℕ at z
    obtain ⟨p,j⟩ := z
    cases i
    · have a := (above t c x r p j u w f hr hx ok).convert ((afterWin p j empty).symm.lift c)
      have b := (above t c x r j p u w f hr hx ok).convert ((afterWin j p empty).symm.lift c)
      apply (Target.fair rfl a b).change
      change _ = 0 + (3:ℕ) + f (.inl ())
      norm_num [Prob.half,Prob.combine,Prob.reciprocal]
      ring
    · let s := pair (single p) (single j)
      have e : p ∈ s.keys := by simp [s,keys,Forest.single]
      change t.Paid _ (delay x r p j u w) _
      rw [delay]
      apply Target.Paid.change (Target.Paid.gt
        (hx.yes (t:=s) (ok (.inr (p,j))) _) ((hx s).1) (c.subset s e)
        (fun _ h => ((hx.over hr) s).2 _ h _ e) _)
      change f (.inr ()) + 1 + 1 = 0 + (2:ℕ) + f (.inr ())
      push_cast
      ring
  · intro i t c x r z u w f hr ok
    change ℕ × ℕ at z
    obtain ⟨p,j⟩ := z
    cases i
    · let C := c.snd (single x)
      have a := (below t c x r p j u w f hr ok).convert ((afterWin p j empty).symm.lift C)
      have b := (below t c x r j p u w f hr ok).convert ((afterWin j p empty).symm.lift C)
      apply (Target.fair rfl a b).change
      change _ = Prob.combine (Prob.reciprocal 3) (0+(3:ℕ)) (0+(2:ℕ)) +
        Prob.combine (Prob.reciprocal 3) (f (.inl (.inl ()))) (f (.inl (.inr ())))
      norm_num [Prob.half,Prob.combine,Prob.reciprocal]
      ring
    · apply (delay_low t c x r p j u w f hr ok).change
      change _ = 0 + 3/2 + f (.inr ())
      ring
  · intro i t c x s g u w f hs hx ok
    apply (hx.yes (t:=single g) (ok g) (w (.inr (x,g)))).change
    change f () + 1 = 0 + (2:ℕ) + f () - 1
    push_cast
    ring
  · intro i t c x s g u w f extra hu hw
    have win := ((c.over x).ahead s).yes (t:=single g) (hu g) (w (.inr (x,g)))
    have lose := ordered (x:=x) (j:=g) (c:=c.above s) (hw (.inr (x,g))) (c.over s) (u g)
    apply (Target.slots (n:=3) (t:=single g) (c:=c) (x:=x) (y:=s) rfl win lose).change
    change (Prob.reciprocal 3).combine (f (.inl ())+extra+1) (f (.inr ())+1) =
      Prob.combine (Prob.reciprocal 3) (0+(1:ℕ)) (0+(1:ℕ)) +
      Prob.combine (Prob.reciprocal 3) (f (.inl ())) (f (.inr ())) + _
    push_cast
    unfold Prob.combine
    ring

end Base

end
end HeapBounds.Upper
