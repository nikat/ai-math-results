import MSSC.PackOccurrence
import MSSC.PackQueryExec

/-! The numerical words presented to the bank. All signs of input
values and weights are allowed. The first key includes the bias. -/
namespace MSSC.Edition2.Dense
open Block Parcel Contraction FloorFilter FloorFilter.Packed

structure Trial where
  X : Feed
  Y : Feed
  Z : Feed
  gate : Nat → Int
  cs : List Lane
  g : Tags.Table
  good : Good cs

namespace Trial
variable (t : Trial) (n : Nat)

def leg (f : Feed) (extra : Nat) : Feed :=
  fun i => (↑(Packed.word t.cs (f i).1 + extra + Tags.label n i t.g),(f i).2)

def first := t.leg n t.X (bias t.cs)
def second := t.leg n t.Y 0
def back : Back :=
  ⟨t.leg n t.Z 0,t.gate,4^t.cs.length,fun k => offset t.cs k.val⟩

def item (x y z : Nat) := Tags.record t.cs (t.X x).1 (t.Y y).1 (t.Z z).1 x y z

theorem keys (x y z : Nat) :
    (t.first n x).1 + (t.second n y).1 - ((t.back n).Z z).1 =
      (t.item x y z).atWidth n t.g := by
  have h := word_le t.good (t.Z z).1
  simp only [first,second,leg,back,item,Tags.record,Tags.Record.atWidth,key]
  omega

variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p) (o : Output) (l : Leg)
    (c : v.Place) (a : v.Address) (u : v.Part)

def event := t.item (v.donor c a u) (v.B c u) (v.T c)

def weight := (t.Z (v.T c)).2 * t.gate c.val *
  ((t.X (v.donor c a u)).2 * (t.Y (v.B c u)).2)

def label :=
  match l with
  | .x => v.donor c a u
  | .y => v.B c u
  | .z => match o with
    | .cell => c.val
    | .union => v.T c

def passed :=
  Tags.residue (volume t.cs) ((t.event v c a u).atWidth v.n t.g) ∈ offsets t.cs

instance : Decidable (t.passed v c a u) := by
  unfold passed
  infer_instance

def term (j : Nat) :=
  if v.active c a ∧ label v o l c a u = j ∧ t.passed v c a u then t.weight v c a u else 0

def amount (j : Nat) :=
  total (2^v.t) fun b => total v.cutCount fun k => t.term v o l c b k j

def result (j : Nat) :=
  total v.cellCount fun z => t.amount v o l z j

end Trial
end MSSC.Edition2.Dense
