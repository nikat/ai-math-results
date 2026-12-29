import HeapBounds.NavFleetProof

/-! A flag changes the quote only on nonempty words. The compiled driver
forgets the flag at the first visit and completion never triggers it. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


namespace Reservation
variable {b : Band}

def cost (u : Reservation b) (w : Routing.Word) :=
  if w = [] then b.a.finish (b.l.mark u.start)
  else u.actions.price (fun x => Nav.price b.a b.e x w)

theorem skip_cost (b : Band) (x : b.l.S) :
    (skip b x).cost = Nav.price b.a b.e (b.l.mark x) := by
  funext w
  cases w with
  | nil =>
    simp only [cost,ite_true,skip,Nav.price,letters,List.map_nil,Machine.quote,
      Machine.charge,Machine.close,zero_add]
    rfl
  | cons a w =>
    simp [cost,skip,Step.price,Step.lift,Step.pure,Dist.point]

end Reservation
namespace Fleet
variable (F : Fleet)

theorem continue_price (i : F.I) (x : (F.band i).a.S) (w : Guard.Word) :
    (F.level.machine F.clear).quote (.inr ⟨i,.inl x⟩) w =
      ((F.band i).a.machine (F.band i).e).quote x w := by
  induction w generalizing x with
  | nil =>
    simp only [Machine.quote,List.map_nil,Machine.charge,Machine.close,zero_add]
    rfl
  | cons a w ih =>
    rw [Machine.price,Machine.price]
    let C := ((F.band i).a.machine (F.band i).e).run (letter a) x
    have e : ((F.level.machine F.clear).run (letter a) (.inr ⟨i,.inl x⟩)).price
        (fun z => (F.level.machine F.clear).quote z w) =
        C.price (fun y => (F.level.machine F.clear).quote (.inr ⟨i,.inl y⟩) w) := by
      cases a <;> rfl
    rw [e,funext ih]

def flag (i : F.I) (u : Reservation (F.band i)) : F.layout.S := .inr ⟨i,.inr u⟩

theorem prepared (i : F.I) (u : Reservation (F.band i)) :
    Nav.price F.level F.clear (F.layout.mark (F.flag i u)) = u.cost := by
  funext w
  cases w with
  | nil =>
    simp only [Reservation.cost,ite_true,Nav.price,letters,List.map_nil,Machine.quote,
      Machine.charge,Machine.close,zero_add]
    rfl
  | cons a w =>
    let r := if a then Guard.Letter.H else Guard.Letter.L
    let C := ((F.band i).a.machine (F.band i).e).run (letter r)
    rw [Reservation.cost,ite_eq_right (List.cons_ne_nil _ _)]
    change (F.level.machine F.clear).quote _ (r::letters w) =
      u.actions.price (fun x => ((F.band i).a.machine (F.band i).e).quote x (r::letters w))
    rw [Machine.price]
    have e : ((F.level.machine F.clear).run (letter r) (F.layout.mark (F.flag i u))).price
        (fun z => (F.level.machine F.clear).quote z (letters w)) =
        (u.actions.bind C).price (fun y => (F.level.machine F.clear).quote (.inr ⟨i,.inl y⟩) (letters w)) := by
      cases a <;> rfl
    rw [e,funext (fun x => F.continue_price i x (letters w)),Step.bind_price]
    exact congrArg u.actions.price (funext fun x => (Machine.price _ x r _).symm)

def delay (i : F.I) (root : ℕ) (u : Reservation (F.band i)) : F.packed.l.Group :=
  (root,F.flag i u)

def keep (i : F.I) (g : (F.band i).l.Group) : F.packed.l.Group := (g.1,F.basic i g.2)

theorem keep_price (i : F.I) (g : (F.band i).l.Group) (d : ℕ) :
    F.packed.shift d (F.keep i g) = (F.band i).shift d g := by
  have h : Nav.price F.level F.clear (F.layout.mark (F.basic i g.2)) =
      Nav.price (F.band i).a (F.band i).e ((F.band i).l.mark g.2) :=
    funext fun w => F.continue_price i _ (letters w)
  change iter F.k _ d [] - Layout.debit F.k d = iter (F.band i).k _ d [] -
    Layout.debit (F.band i).k d
  erw [h,F.equal i]

theorem delay_price (i : F.I) (root : ℕ) (u : Reservation (F.band i)) (d : ℕ) :
    F.packed.shift d (F.delay i root u) = iter F.k u.cost d [] - Layout.debit F.k d := by
  rw [← F.prepared i u]
  rfl

#print axioms delay_price
end Fleet
end
end HeapBounds.Upper
