import MSSC.PackIncrementSingle

/-! A profile asks whether a disjoint pair with prescribed layer
sizes, a vanishing residual and positive weight hits a given address.
The test is made on the actual input words. -/
namespace MSSC.Edition2.Evidence
open Dense Dense.Contraction Dense.Parcel

def output (l : Leg) (x y z : Nat) :=
  match l with
  | .x => x
  | .y => y
  | .z => z

def gap (X Y Z : Feed) (x y z : Nat) :=
  (X x).1 + (Y y).1 - (Z z).1

def weight (X Y Z : Feed) (x y z : Nat) :=
  (Z z).2 * ((X x).2 * (Y y).2)

def Admissible (n B : Nat) (X Y Z : Feed) : Prop :=
  ∀ x y z, x < 2^n → y < 2^n → z < 2^n → Suffix.Union n x y z →
    0 ≤ gap X Y Z x y z ∧ (gap X Y Z x y z).natAbs < 2^B ∧
    0 ≤ weight X Y Z x y z

def Hit (n a b : Nat) (l : Leg) (X Y Z : Feed) (j : Nat) : Prop :=
  ∃ x y z, x < 2^n ∧ y < 2^n ∧ z < 2^n ∧ Suffix.Union n x y z ∧
    ones n x = a ∧ ones n y = b ∧ gap X Y Z x y z = 0 ∧
    output l x y z = j ∧ 0 < weight X Y Z x y z

end MSSC.Edition2.Evidence
