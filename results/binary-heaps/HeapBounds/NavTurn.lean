import HeapBounds.NavReveal

/-! Realizing exposure on either side of the boundary. A pending
child is never exposed as if it were a regular unordered pair. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

namespace Wake
variable {n v h p : ℕ} {a : Level n v h p} {l : Layout a}


def below (M : Device a) (hp : p ≤ v+1) : Turn (M.up hp).l where
  action := expose a
  code s w :=
    match s with
    | .inl _ => w s
    | .inr t =>
      match (t.1 : M.Out) with
      | .inr _ => w s
      | .inl g => greater g.1 t.2.1 (w (M.direct hp g t.2)) (w (M.direct hp t.2 g))
  law := by
    intro t c s w f ok
    rcases s with ⟨r,k⟩ | z
    · apply (ok (.inl (r,k))).change
      exact (expose_d a _ _).symm
    · change M.Out × M.l.Group at z
      obtain ⟨g|i,u⟩ := z
      · have he : (M.l.body g.2).size = (M.l.body u.2).size :=
          Nat.succ.inj ((M.l.body_size g.2).trans (M.l.body_size u.2).symm)
        apply (Target.fair (x:=g.1) (y:=u.1) (c:=c) he
          (ok (M.direct hp g u)) (ok (M.direct hp u g))).change
        exact (expose_u a (M.l.mark g.2) (M.l.mark u.2) f).symm
      · apply (ok (.inr (.inr i,u))).change
        exact (expose_q a _ _ _).symm
  high := split_high hp
  low := split_low hp

def above (l : Layout a) (e : IsEmpty a.Pending) : Turn (l.next e) where
  action := expose a
  code s w :=
    match s with
    | .inl _ => w s
    | .inr z => greater z.1.1 z.2.1 (w (l.direct e z.1 z.2)) (w (l.direct e z.2 z.1))
  law := by
    intro t c s w f ok
    rcases s with ⟨r,k⟩ | z
    · apply (ok (.inl (r,k))).change
      exact (expose_d a _ _).symm
    · change l.Group × l.Group at z
      obtain ⟨g,u⟩ := z
      have he : (l.body g.2).size = (l.body u.2).size :=
        Nat.succ.inj ((l.body_size g.2).trans (l.body_size u.2).symm)
      apply (Target.fair (x:=g.1) (y:=u.1) (c:=c) he
        (ok (l.direct e g u)) (ok (l.direct e u g))).change
      exact (expose_u a (l.mark g.2) (l.mark u.2) f).symm
  high := by
    intro z f
    change a.Next at z
    rcases z with x | (⟨x,y⟩|⟨x,y⟩)
    · exact expose_d a _ _
    · change (expose a (a.unknown x y)).price _ = _
      erw [expose_u]
      exact fair_h x y f
    · exact (e.false x).elim
  low := by
    intro z f
    change a.Next at z
    rcases z with x | (⟨x,y⟩|⟨x,y⟩)
    · exact expose_d a _ _
    · change (expose a (a.unknown x y)).price _ = _
      erw [expose_u]
      change _ = (((Step.mix Prob.half (a.orderedL true x y) (a.orderedL true y x)).map Sum.inl).tests 1).price f
      conv_rhs => erw [Step.tests_price,Step.map_price,Step.mix_price,Nat.cast_one]
      rfl
    · exact (e.false x).elim

def sealedTurn (M : Device a) (D : Turn M.l) : Turn M.sealed where
  action := D.action
  code := D.code
  law := by
    intro t c s w f ok
    have e : M.l.onState t c w f := by
      rintro (⟨r,k⟩|x)
      · exact ok (.inl (r,k))
      · exact ok (.inr x)
    rcases s with ⟨r,k⟩ | y
    · exact D.law t c (.inl (r,k)) w f e
    · exact D.law t c (.inr y) w f e
  high := by
    intro x f
    have eq (s : a.S) :
        (a.sealBoundary.high true s).price f = (a.high true s).price f := by
      cases s <;> rfl
    exact (congrArg (D.action x).price (funext eq)).trans ((D.high x f).trans (eq x).symm)
  low := by
    intro x f
    let g := fun i => (a.resolve i).price (fun z => f (.inl z))
    have eq (s : a.S) :
        (a.sealBoundary.low true s).price f = (a.low true s).price g := by
      cases s with
      | inl j =>
        have eg : (fun q => g (.inl q)) = fun q => f (.inl q) :=
          funext fun q => zero_add _
        change (a.knownL true j).price (fun q => f (.inl q)) =
          (a.knownL true j).price (fun q => g (.inl q))
        rw [eg]
        rfl
      | inr j => exact Step.bind_price (a.L true j) a.resolve (fun q => f (.inl q))
    exact (congrArg (D.action x).price (funext eq)).trans ((D.low x g).trans (eq x).symm)

open Realization
def turn31 : Turn thirtyOneLabels.l := below fifteenLabels (by decide)
def turn5 : Turn labels5 := sealedTurn unsealedLabels (below thirtyOneLabels (by decide))
def turn6 : Turn labels6 := above labels5 e5
def turn7 : Turn labels7 := above labels6 e6

#print axioms turn5
end Wake
end
end HeapBounds.Upper
