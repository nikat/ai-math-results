import MSSC.PackEvidenceLayers
import MSSC.PackChannels
import MSSC.EmitTags

/-! Select one of the three pairs of next bits on the original
arguments. The bit tests move with their arguments under all roles. -/
namespace MSSC.Edition2.Evidence
open RAM RAM.Flow Covering Mixed Dense Dense.Contraction

variable {g : Nat} (t : Tape g) (r : Roles) (e d b : Nat)

def leg := if r.tof 2 = 0 then Leg.x else if r.tof 2 = 1 then Leg.y else Leg.z

def slot {n : Nat} (i : Index n) :=
  if r.tof 2 = 0 then complement i else if r.tof 2 = 1 then complement i else i

theorem slot_iff {n : Nat} (x y z i : Index n) :
    output (leg r) x.val y.val z.val = (slot r i).val ↔ EmitK.destination r x y z = i := by
  have eq (a : Index n) : a.val = (complement i).val ↔ complement a = i := by
    constructor
    · intro h
      rw [Fin.ext h,complement_complement]
    · intro h
      rw [← h,complement_complement]
  rw [EmitK.destination_cases,leg,slot]
  split
  · exact eq x
  · split
    · exact eq y
    · exact ⟨Fin.ext,congrArg Fin.val⟩

def coefficients := EmitK.factor t.β t.k t.left t.right (fun _ => 1) e d
def channel := EmitK.channel t.β t.k t.left t.right r (fun _ => 1) e d
def payload := EmitK.tagPayload t.β t.k t.left t.right r (fun _ => 1) b
def residualAt := roleResidual t.β t.left t.right t.k (AxisK.minima t.n t.m) r

def extend {n : Nat} (v w : Table n) : Parcel.Feed :=
  fun j => if h : j < 2^n then (v ⟨j,h⟩,w ⟨j,h⟩) else (0,0)

theorem extend_at {n : Nat} (v w : Table n) (x : Index n) :
    extend v w x.val = (v x,w x) := dite_eq_left x.isLt

def X := extend (t.X r) (coefficients t e d (r.inv 0))
def Y := extend (t.Y r) (coefficients t e d (r.inv 1))
def Z := extend (t.Z r) (fun i => coefficients t e d (r.inv 2) (complement i))

theorem gap_eq (x y z : Index t.n) :
    gap (X t r e d) (Y t r e d) (Z t r e d) x.val y.val z.val = residualAt t r x y z := by
  rw [gap,X,Y,Z,extend_at,extend_at,extend_at]
  rfl

theorem weight_eq (x y z : Index t.n) :
    weight (X t r e d) (Y t r e d) (Z t r e d) x.val y.val z.val = channel t r e d x y z := by
  rw [weight,X,Y,Z,extend_at,extend_at,extend_at,Int.mul_comm]
  rfl

theorem channel_nonneg (x y z : Index t.n) : 0 ≤ channel t r e d x y z := by
  rw [channel,EmitK.channel_eq]
  split <;> split <;> decide

end MSSC.Edition2.Evidence
