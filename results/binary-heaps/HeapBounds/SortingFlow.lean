import HeapBounds.SortingPath
import HeapBounds.SortingLaw

/-! Concatenating comparison computations. Each computation reveals a
mark and outputs physical labels. Its continuation has to have a price
depending only on the mark, on the output forest. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option Elab.async false


open Truncation
variable {α β γ δ : Type}

structure Flow (α β : Type) where
  before : Forest
  after : β → Forest
  mark : β → α
  code : Chain β
  law : Concrete.Dist α
  fee : ℝ
  path : ∀ v : Val, Path v code
  ok : ∀ (t : Target) (w : β → Prog) (f : α → ℝ),
    (∀ z, t.Paid (after z) (w z) (f (mark z))) →
      t.Paid before (code w) (fee + law.eval f)

namespace Flow

variable (a : Flow α β)

def get (v : Val) := (a.path v).output
def label (v : Val) := a.mark (a.get v)

def unit (before : Forest) (f : β → α) (x : β) : Flow α β where
  before := before
  after _ := before
  mark := f
  code w := w x
  fee := 0
  path v := Path.stop v x
  law := Dist.point (f x)
  ok _ _ _ h := (h x).change (zero_add _).symm

theorem unique {v : Val} {x y : β} (h : ∀ w : β → Prog, (w x).run v = (w y).run v) :
    x = y := by
  by_contra ne
  have a := h (fun z => if z = x then .pure .nil else .pure (.node 0 .nil .nil))
  simp [Ne.symm ne,Prog.run] at a

theorem unit_get (b : Forest) (f : β → α) (x : β) (v : Val) :
    (unit b f x).get v = x :=
  unique (v:=v) (fun w => (( (unit b f x).path v).run w).symm)

structure Extension (b : β → Flow γ δ) where
  priced : α → ℝ
  transition : α → Concrete.Dist γ
  endState : δ → Forest
  label : δ → γ
  compatible : ∀ x, (b x).before = a.after x
  final : ∀ x y, (b x).after y = endState y
  result : ∀ x y, (b x).mark y = label y
  charge : ∀ x, (b x).fee = priced (a.mark x)
  next : ∀ x f, (b x).law.eval f = (transition (a.mark x)).eval f

variable (b : β → Flow γ δ) (h : a.Extension b)

def bind (h : a.Extension b) : Flow γ δ where
  before := a.before
  after := h.endState
  mark := h.label
  code w := a.code (fun x => (b x).code w)
  law := a.law.bind h.transition
  fee := a.fee + a.law.eval h.priced
  path v := (a.path v).bind (X:=fun x => (b x).code) (fun x => (b x).path v)
  ok t w f hw := by
    have q := a.ok t (fun x => (b x).code w)
      (fun i => h.priced i + (h.transition i).eval f) (fun x => by
        rw [← h.compatible x,← h.charge x,← h.next x f]
        exact (b x).ok t w f (fun y => by rw [h.final,h.result]; exact hw y))
    rw [Dist.add,← add_assoc] at q
    exact q

theorem bind_get (v : Val) :
    (a.bind b h).get v = (b (a.get v)).get v := by
  apply unique (v:=v)
  intro w
  exact (((a.bind b h).path v).run w).symm.trans
    ((((a.path v).run (fun x => (b x).code w))).trans (((b (a.get v)).path v).run w))

end Flow
end
end HeapBounds.Upper

#print axioms HeapBounds.Upper.Flow.bind_get
