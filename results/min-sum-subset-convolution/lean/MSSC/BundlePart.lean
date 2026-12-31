import MSSC.PayCore

/-! Several splits share one trial modulus. The split index belongs
to the occurrence, so repeated cells remain separate. -/
namespace MSSC.Covering.Bundle
open Tier Mixed ExactFilter RAM.Flow

structure Part (n : Nat) where
  plan : Tier.Plan n
  field : Fin n → Bool
  opened : Join.Label n → Bool
  maps : Nat → MapSpec n

variable {n : Nat}
variable (p : Part n) (β k : Nat) (f g h : Table n)

def Part.active := p.plan.active p.field p.opened p.maps
def Part.keys := PayK.labels p.plan p.field p.opened
def Part.stage (i : Nat) := p.plan.stagePlan p.field p.maps i
def Part.pool (i : Nat) := p.plan.pool p.field p.opened p.maps β k f g h i
def Part.hits (i V : Nat) := ShiftK.answer (p.stage i) β k V f g h
def Part.genuine := CellSumK.original p.plan p.field p.opened p.maps β k f g h
def Part.gross (i V : Nat) := CellSumK.gross p.plan p.field p.opened p.maps β k f g h i V

variable (ps : List (Part n))

def Uniform (r : Roles) (K : Nat) : Prop :=
  ∀ p ∈ ps, p.plan.r = r ∧ p.plan.Whole p.field ∧ p.plan.capacity p.field = K

def active := ps.flatMap Part.active

def pool (i : Nat) : Joint.Pool :=
  let es := ps.flatMap (fun p => (p.pool β k f g h i).events)
  ⟨es.length,es⟩

def movers (J : Nat) := (List.range J).map (pool β k f g h ps)

def genuine (r : Roles) (K : Nat) :=
  Joint.genuine (shiftedInputForm β f g k h r) K (active ps)

end MSSC.Covering.Bundle
