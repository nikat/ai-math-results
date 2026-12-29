import HeapBounds.NavSolved

/-! A sufficient description of the history for future scheduling.
Physical label names and parcel prices need not appear in this
finite alphabet. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


open Inventory Inventory.Pairing


namespace Row
variable {s : Shelf} {d : ℕ}

abbrev Token (s : Shelf) := Option (Role × s.live.a.S)

def token : Row s d → Token s
  | .inl (u,g) => some (u,s.live.l.mark g.2)
  | .inr _ => none

def describe (normal : s.live.a.S → s.live.a.S) (fallback : s.live.a.S) :
    Token s → Tag s.live.a.S
  | some (u,x) => (u,normal x)
  | none => (.retired,fallback)

theorem token_label (normal : s.live.a.S → s.live.a.S) (fallback : s.live.a.S)
    (x : Row s d) :
    describe (s:=s) normal fallback (token x) = label normal fallback x := by
  cases x <;> rfl

end Row

namespace Wake
namespace Policy
variable {s : Shelf} (p : Policy s) (d : ℕ)

def nextToken : Mark s → Row.Token s.next
  | some (u,t) =>
    let j := role s.live.a p.q u t
    if j = .retired then none else some (j,t)
  | none => none

theorem token_output (y : Result s d) :
    Row.token (p.output d y) = p.nextToken (mark d y) := by
  rcases y with ⟨u,g⟩|y
  · unfold output mark nextToken row
    dsimp only
    split_ifs <;> rfl
  · rfl

theorem describe_next (normal : s.live.a.Next → s.live.a.Next)
    (fallback : s.live.a.Next) (t : Mark s) :
    Row.describe (s:=s.next) normal fallback (p.nextToken t) =
      p.nextLabel normal fallback t := by
  rcases t with _ | ⟨u,x⟩
  · rfl
  · unfold nextToken nextLabel rawLabel
    dsimp only
    split <;> rfl

def tokenRate : Duo (Row.Token s) → ℝ
  | (u,some x,some y) => Duo.rate (p.gate d) (fun _ _ => 0) (p.hold d) (u,x,y)
  | _ => 0

theorem token_rate (z : Duo (Row s (d+1))) :
    p.tokenRate d (Duo.map Row.token z) = p.rate d z := by
  rcases z with ⟨u,x,y⟩
  cases x <;> cases y <;> rfl

def tokenLaw : Duo (Row.Token s) → Concrete.Dist (Mark s)
  | (.left,some x,some y) =>
    (Nav.combine s.live.a s.live.e x.2 y.2).out.map (fun t => some (.left,t))
  | (.keep,some x,some y) =>
    (Nav.combine s.live.a s.live.e x.2 y.2).out.map (fun t => some (.keep,t))
  | _ => Dist.point none

theorem token_law (r : ℕ) (z : Duo (Row s (d+1))) (f : Mark s → ℝ) :
    (tokenLaw (s:=s) (Duo.map Row.token z)).eval f = ((p.task d).law (r,z)).eval f := by
  rcases z with ⟨u,x,y⟩
  cases u <;> cases x <;> cases y <;> rfl

def tokenProduct : List (ℕ × Duo (Row.Token s)) → Concrete.Dist (List (Mark s))
  | [] => Dist.point []
  | (_,z)::zs => (tokenLaw (s:=s) z).bind (fun x => (tokenProduct zs).map (x :: ·))

theorem token_product (rs : List ℕ) (zs : List (Duo (Row s (d+1)))) (f : List (Mark s) → ℝ) :
    (tokenProduct (s:=s) (rs.zip (zs.map (Duo.map Row.token)))).eval f =
      ((p.task d).product (rs.zip zs)).eval f := by
  induction rs generalizing zs f with
  | nil => rfl
  | cons r rs ih =>
    cases zs with
    | nil => rfl
    | cons z zs =>
      simp only [List.map_cons,List.zip_cons_cons,tokenProduct,Task.product,Dist.bind,Dist.map]
      rw [p.token_law d]
      exact congrArg _ (funext fun t => ih zs (fun ts => f (t::ts)))

#print axioms token_product
end Policy
end Wake
end
end HeapBounds.Upper
