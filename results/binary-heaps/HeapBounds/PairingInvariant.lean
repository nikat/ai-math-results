import HeapBounds.PairingOrder

/-! A routed price and the output tests for each pool are unchanged
when an open pair is stored in the opposite order. -/
namespace HeapBounds.Inventory.Pairing
open Lower.Sorting Truncation Truncation.Concrete Swap
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false

variable {n v c p : ℕ} {a : Level n v c p}

namespace OrderLaw
variable (o : OrderLaw a)
open Transition

theorem run (b : Bool) {x y} (q : o.pattern.state x y) :
    Agree o.pattern.state ((a.machine o.empty).run b x) ((a.machine o.empty).run b y) := by
  cases b
  · apply Agree.map (o.law.low true q)
    intro i j z
    cases z with
    | l u => exact u
    | @r x _ u => exact (o.empty.false x).elim
  · exact o.law.high true q

theorem quote (w : Guard.Word) : Related o.pattern.state
    (fun x => (a.machine o.empty).quote x w) (fun x => (a.machine o.empty).quote x w) := by
  induction w with
  | nil =>
    intro x y h
    simp only [Machine.quote,List.map_nil,Machine.charge,Machine.close,zero_add]
    exact o.law.finish h
  | cons b w ih =>
    intro x y h
    exact ((a.machine o.empty).price x b w).trans
      ((o.run (letter b) h ih).trans ((a.machine o.empty).price y b w).symm)

theorem vacancy_eq {x y u v : a.S} (hx : o.pattern.state x u) (hy : o.pattern.state y v)
    {f : a.Next → ℝ} (h : Related o.higher.state f f) :
    vacancy a o.empty x y f = vacancy a o.empty u v f :=
  (o.lift_law.vacant true (.d hx hy)).eval h

variable [Fintype a.S]

def output (f : a.Next → ℝ) (x : a.Next) := f (o.up.normal x)

theorem left {f : a.Next → ℝ} (x y : a.S) :
    vacancy a o.empty (o.normal x) (o.normal y) (Transition.left a (o.output f)) =
    vacancy a o.empty x y (Transition.left a (o.output f)) := by
  symm
  apply o.vacancy_eq (o.norm x) (o.norm y)
  intro i j e
  cases e with
  | l h => rfl
  | r h =>
    cases h with
    | u i j => exact congrArg f (o.up.stable (.r (.u i j)))
    | rev i j => exact congrArg f (o.up.stable (.r (.rev i j)))
    | q _ _ => rfl

theorem right {f : a.Next → ℝ} (x y : a.S) :
    vacancy a o.empty (o.normal x) (o.normal y) (Transition.right a (o.output f)) =
    vacancy a o.empty x y (Transition.right a (o.output f)) := by
  symm
  apply o.vacancy_eq (o.norm x) (o.norm y)
  intro i j e
  cases e with
  | l h =>
    cases h with
    | d i j => exact congrArg f (o.up.stable (.l (.d i j)))
    | e _ _ => rfl
  | r h => rfl

end OrderLaw
end
end HeapBounds.Inventory.Pairing
