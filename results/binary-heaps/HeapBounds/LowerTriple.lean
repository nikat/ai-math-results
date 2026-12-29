import HeapBounds.LowerDeviceVisit

/-! Programs on three labels. In a delayed call the untouched
leaf becomes the free label and the tested pair is stored in order. -/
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

def model : Device triple where
  l := {
    K := ℕ
    O := ℕ × ℕ
    known := fun _ => ()
    other := fun _ => ()
    rest := single
    bare := fun z => (single z.1).pair (single z.2)
    ksize := fun _ => rfl
    osize := fun _ => rfl }
  G := ℕ
  shape := id
  pending := fun _ => ()

def fill (x p j : ℕ) (u : model.l.Raise) (w : model.l.Settle) :=
  greater x p (u j) (w (.inr (x,j)))

def ordinary (x r p j : ℕ) (u : model.l.Settle) (w : model.Out → Prog) :=
  fill x p j (fun z => greater x r (u (.inl (p,z))) (w (.inl (x,.inl (p,z)))))
    (fun z => w (.inl (p,z)))

def delay (x r p j : ℕ) (u : model.l.Settle) (w : model.Out → Prog) :=
  greater x p (greater x r (u (.inr (p,j))) (w (.inr (j,x,p)))) (w (.inr (j,p,x)))

def driver : model.Program where
  fill := fun _ => fill
  plain := fun i x r z u w => if i then delay x r z.1 z.2 u w
    else greater z.1 z.2 (ordinary x r z.1 z.2 u w) (ordinary x r z.2 z.1 u w)
  refill := fun _ => fill

theorem above (t : Target) (c : Ctx) (x r p j : ℕ) (u : model.l.Settle)
    (w : model.Out → Prog) (f : triple.S → ℝ) (hr : c.Over r)
    (hx : c.Ahead x r) (ok : model.l.onState t c u f) :
    t.Paid (c.plug (top p (single j))) (ordinary x r p j u w) (f (.inl ()) + 1 + 1) :=
  ((hx.over hr).ahead p).yes (t := single j)
    (hx.yes (t := top p (single j)) (ok (.inl (p,j))) _) _

theorem below (t : Target) (c : Ctx) (x r p j : ℕ) (u : model.l.Settle)
    (w : model.Out → Prog) (f : triple.S ⊕ triple.Pending → ℝ) (hr : c.Over r)
    (ok : model.onOut t c w f) :
    t.Paid (c.plug (insert x (top p (single j)))) (ordinary x r p j u w)
      ((Prob.reciprocal 3).combine (f (.inl (.inl ())) + 1 + 1) (f (.inl (.inr ())) + 1)) := by
  apply Target.slots rfl
  · exact ((c.over x).ahead p).yes (t:=single j)
      ((hr.ahead x).no (t := top p (single j)) (ok (.inl (x,.inl (p,j)))) _) _
  · let l := insert x (single j)
    exact (ok (.inl (p,.inr (x,j)))).le
      ((c.above p).subset l (by simp [l,Forest.insert,Forest.single,keys]))
      ((c.over p l).1) (fun _ h => (c.over p l).2 _ h _ (by simp [l,Forest.insert,Forest.single,keys])) _

end Base

end
end HeapBounds.Upper
