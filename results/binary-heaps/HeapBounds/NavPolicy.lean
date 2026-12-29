import HeapBounds.NavTurn

/-! Compare the child roots, orient the winning child and apply
the optional guard only when both successors can be identified.
The program may stop at any fork with an arbitrary continuation. -/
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


def offer (a : Level n v h p) (accept : a.Pair → Bool) : a.S → a.S → Step a.Directed 1
  | .inl x,.inl y =>
    let t := (x,y)
    ⟨(Level.bit (accept t):ℝ),⟨by positivity,by exact_mod_cast Level.bit_le _⟩,
      a.choice (accept t) t⟩
  | x,y => (Step.pure (.d x y)).lift (by decide)

def decidePair (l : Layout a) (accept : a.Pair → Bool) (x : l.S) (y : l.Group)
    (w : l.Fork → Prog) :=
  match x,y.2 with
  | .inl (p,k), .inl (q,j) => l.choose (accept (l.dual k j)) p k y.1 q j w
  | _,_ => w (.dir x y)

def branch (l : Layout a) (t : Target) (c : Ctx) (w : l.Fork → Prog) (f : a.Directed → ℝ) :=
  ∀ z, t.Paid (c.plug (l.forkOrder z)) (w z) (f (l.forkState z))

theorem offer_ok (t : Target) (c : Ctx) (accept : a.Pair → Bool) (x : l.S) (y : l.Group)
    (w : l.Fork → Prog) (f : a.Directed → ℝ) (ok : branch l t c w f) :
    t.Paid (c.plug (.pair (l.body x) (l.full y))) (decidePair l accept x y w)
      ((offer a accept (l.mark x) (l.mark y.2)).price f) := by
  rcases x with ⟨p,k⟩|s <;> rcases y with ⟨r,⟨q,j⟩|u⟩
  · apply (Layout.choice_ok t c (accept (l.dual k j)) p k r q j w f ok).change
    exact add_comm _ _
  · exact (ok (.dir (.inl (p,k)) (r,.inr u))).change (zero_add _).symm
  · exact (ok (.dir (.inr s) (r,.inl (q,j)))).change (zero_add _).symm
  · exact (ok (.dir (.inr s) (r,.inr u))).change (zero_add _).symm

namespace Turn
variable (D : Turn l) (accept : a.Pair → Bool)

def follow (x y : a.S) := (D.action x).bind (fun z => offer a accept z y)

def openFirst (x : l.S) (y : l.Group) (w : l.Fork → Prog) :=
  D.code x (fun s => decidePair l accept s y w)

theorem follow_ok (t : Target) (c : Ctx) (x : l.S) (y : l.Group)
    (w : l.Fork → Prog) (f : a.Directed → ℝ) (ok : branch l t c w f) :
    t.Paid (c.plug (.pair (l.body x) (l.full y))) (D.openFirst accept x y w)
      ((D.follow accept (l.mark x) (l.mark y.2)).price f) := by
  rw [follow,Step.bind_price]
  exact D.law t (c.fst (l.full y)) x _ _ (fun s => offer_ok t c accept s y w f ok)

def select (x y : a.S) : Step a.Next 3 :=
  ((Step.mix Prob.half (D.follow accept x y) (D.follow accept y x)).map Sum.inl).tests 1

abbrev Position (l : Layout a) := ℕ × l.Fork

def resolve (x y : l.Group) (w : Position l → Prog) :=
  greater x.1 y.1
    (D.openFirst accept x.2 y fun z => w (x.1,z))
    (D.openFirst accept y.2 x fun z => w (y.1,z))

theorem select_ok (t : Target) (c : Ctx) (x y : l.Group)
    (w : Position l → Prog) (f : a.Next → ℝ)
    (ok : ∀ u : Position l, t.Paid (c.plug (.top u.1 (l.forkOrder u.2)))
      (w u) (f (.inl (l.forkState u.2)))) :
    t.Paid (c.plug (.pair (l.full x) (l.full y))) (D.resolve accept x y w)
      ((D.select accept (l.mark x.2) (l.mark y.2)).price f) := by
  have he : (l.body x.2).size = (l.body y.2).size :=
    Nat.succ.inj ((l.body_size x.2).trans (l.body_size y.2).symm)
  rw [select,Step.tests_price,Step.map_price,Step.mix_price,Nat.cast_one]
  exact Target.fair (x:=x.1) (y:=y.1) (c:=c) he
    (D.follow_ok accept t (c.above x.1) x.2 y _ _ (fun z => ok (x.1,z)))
    (D.follow_ok accept t (c.above y.1) y.2 x _ _ (fun z => ok (y.1,z)))

#print axioms select_ok
end Turn
end Wake
end
end HeapBounds.Upper
