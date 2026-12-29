import HeapBounds.PairingPool

/-! Quotienting plain children above the boundary. Directional and
guarded states retain the order of their distinguished sides. -/
namespace HeapBounds.Inventory.Pairing
open Lower.Sorting Truncation Truncation.Concrete Swap
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false

variable {n v c p : ℕ} {a : Level n v c p}

structure OrderLaw (a : Level n v c p) where
  pattern : Pattern a
  law : pattern.Law
  repr : Reps pattern
  empty : IsEmpty a.Pending

namespace OrderLaw

def sealPattern : Pattern layer5 := ⟨r63.known,r63.plain,Eq⟩

theorem sealed_law : sealPattern.Law where
  J d _ _ h := (Swap.law63.J d h).lift (p:=by decide)
  K d _ _ h := (Swap.law63.K d h).lift (p:=by decide)
  H d _ _ h := (Swap.law63.H d h).lift (p:=by decide)
  L d _ _ h := by
    apply Agree.lift
    case p => decide
    apply Agree.map (Q:=sealPattern.returned) (R:=r63.state) (i:=Sum.inl) (j:=Sum.inl)
    · apply Agree.bind (Swap.law63.L d h)
      intro i j z
      cases z with
      | l q => exact (Agree.same q).lift (p:=by decide)
      | r q => exact Swap.law63.clear true q
    · exact fun _ _ g => .l g
  P _ x := Empty.elim x
  clear _ x := Empty.elim x
  finish := Swap.law63.finish

def base : OrderLaw layer5 :=
  ⟨sealPattern,sealed_law,⟨reps63.known,reps63.plain,⟨id,fun _ => rfl,fun _ _ h => h⟩⟩,⟨Empty.elim⟩⟩

variable (o : OrderLaw a)

def higher : Pattern (a.upper o.empty) :=
  ⟨o.pattern.Dir,o.pattern.Plain,Eq⟩

theorem lift_law : o.higher.Law where
  J := o.law.j
  K := o.law.k
  H := o.law.higher
  L d _ _ h := by
    cases h with
    | u s t => exact (((o.law.ordered d s t).mix (o.law.ordered d t s) _).map
        (fun _ _ g => Either.l g)).tests _
    | rev s t => exact (((o.law.ordered d s t).swap (o.law.ordered d t s)).map
        (fun _ _ g => Either.l g)).tests _
    | @q x _ _ _ s t => exact (o.empty.false x).elim
  P _ x := Empty.elim x
  clear _ x := Empty.elim x
  finish := o.law.complete

def up [Fintype a.S] : OrderLaw (a.upper o.empty) :=
  ⟨o.higher,o.lift_law,⟨o.repr.direct,
    o.repr.plainChild (fun x => (Fintype.equivFin _ x).val)
      (fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)),
    ⟨id,fun _ => rfl,fun _ _ h => h⟩⟩,⟨Empty.elim⟩⟩

def normal := o.repr.both.pick
def exposed := o.repr.known.pick

theorem norm (x : a.S) : o.pattern.state x (o.normal x) := o.repr.both.good x
theorem stable {x y} (h : o.pattern.state x y) : o.normal x = o.normal y := o.repr.both.same h

end OrderLaw
end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.OrderLaw.up
