import HeapBounds.PairProfile

/-! Closure under a high or low visit, including a pending state
cleared at the 63-key boundary. -/
namespace HeapBounds.Truncation.Concrete.Count
open Boundary Closing
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Profile
open Separate
variable {f : layer5.S → ℝ}

def high (s : Profile f) : Profile (fun t => (run5.run true t).price f) where
  d := (left (fun x => top.highFee true (known x Closing.fixed))).add s.dj
  a := (left (fun x => top.highFee true (sideE false x Closing.fixed))).add s.aj
  b := (left (fun x => top.highFee true (sideE true x Closing.fixed))).add s.bj
  u :=
    let a := left (B := S31) (fun x => (bottom.highFee true x).plus (Value.ofNat 2))
    (fair a a.flip).add (fair s.dj s.dj.flip)
  q := (left (fun x => top.highFee true (owed x Closing.fixed))).add
    (s.q.draw (level31.pending true))

def lowKnown (s : Profile f) :
    Separate (fun x y => (run5.run false (known x y)).price f) :=
  (left (fun x => top.lowFee true (known x Closing.fixed))).add s.ordinary

def lowA (s : Profile f) :
    Separate (fun x y => (run5.run false (sideE false x y)).price f) :=
  (left (fun x => top.lowFee true (sideE false x Closing.fixed))).add s.first

def lowB (s : Profile f) :
    Separate (fun x y => (run5.run false (sideE true x y)).price f) :=
  (left (fun x => top.lowFee true (sideE true x Closing.fixed))).add s.second

def openFee (x : S31) := bottom.orderedFee true x Closing.fixed

def looseFee : Separate (fun x y => (unsealed.low true (loose x y)).fee) :=
  let a := left (B := S31) openFee
  (fair a a.flip).add (Separate.const (Value.ofNat 1))

def loosePay (s : Profile f) :
    Separate (fun x y => (run5.run false (loose x y)).price f) := by
  refine (looseFee.add (fair s.ordinary s.ordinary.flip)).change ?_
  intro x y
  let a := (unsealed.low true (loose x y)).fee
  let d := (unsealed.vacant true (.d x y)).out
  let e := (unsealed.vacant true (.d y x)).out
  change a + Prob.half.combine (d.eval f) (e.eval f) =
    a + Prob.half.combine (d.eval fun _ => 0) (e.eval fun _ => 0) +
    Prob.half.combine (d.eval f) (e.eval f)
  simp [Dist.const,Prob.combine]

def owedPay (s : Profile f) :
    Separate (fun x y => (run5.run false (owed x y)).price f) :=
  let charge := left (B := S31) (fun x => top.lowFee true (owed x Closing.fixed))
  let a := left (B := S31) (fun x => top.clearFee true (x, Closing.fixed))
  let settle := level31.clear true
  (charge.add (fair (a.draw settle) (a.flip.draw settle))).add
    (fair (s.ordinary.draw settle) (s.ordinary.flip.draw settle))

def low (s : Profile f) : Profile (fun t => (run5.run false t).price f) where
  d := s.lowKnown
  a := s.lowA
  b := s.lowB
  u := s.loosePay
  q := s.owedPay

def words : ∀ w : Guard.Word, Profile (fun x => run5.quote x w)
  | [] => last.adjust (by intro x; exact (zero_add _).symm)
  | .H :: w => (words w).high.adjust (fun x => (run5.price x .H w).symm)
  | .L :: w => (words w).low.adjust (fun x => (run5.price x .L w).symm)

end Profile
end
end HeapBounds.Truncation.Concrete.Count

#print axioms HeapBounds.Truncation.Concrete.Count.Profile.words
