import MSSC.PackCandidateInput
import MSSC.PackRoundClosePositive

/-! Fix the numerical feeds and the order. Each candidate uses its
own prefix of the linear map, while all true cells and their cuts
retain exactly the same indices. -/
namespace MSSC.Edition2.Dense
open Block Parcel Contraction FloorFilter FloorFilter.Packed

variable {m d r : Nat} {p : Sheet m d r}

def Pattern.round (v : Pattern p) (j : Nat) : Pattern p :=
  {v with t := Rounds.tau v.n v.cutCount v.t j}

structure Pass (p : Sheet m d r) where
  v : Pattern p
  B : Nat
  X : Feed
  Y : Feed
  Z : Feed
  good : Evidence.Admissible v.n B X Y Z
  sound : v.Sound
  positive : 0 < B
  short : v.cutCount.log2 ≤ v.n
  cap : v.t ≤ v.cutCount.log2

inductive Mode | count | first | second | final deriving DecidableEq

def Mode.feed (u : Mode) (l : Leg) (F : Feed) : Feed :=
  fun j => ((F j).1,
    match u,l with
    | .final,_ => (F j).2
    | .first,.x | .second,.y => (F j).1
    | _,_ => 1)

namespace Pass
variable (w : Pass p)

abbrev Flag := w.v.Place → Bool
abbrev Lanes := {cs : List Lane // Good cs}
def last := Rounds.jMax w.v.n w.v.cutCount
def point (j : Nat) := w.v.round j
def data : Rounds.DataSet w.v.cellCount w.v.cutCount :=
  fun c u => ((w.X (w.v.A c u)).1,(w.Y (w.v.B c u)).1,(w.Z (w.v.T c)).1)
def mass (c : w.v.Place) (u : w.v.Part) :=
  Evidence.weight w.X w.Y w.Z (w.v.A c u) (w.v.B c u) (w.v.T c)
def target (c : w.v.Place) := (w.Z (w.v.T c)).1

def trial (cs : Lanes) (mode : Mode) (gate : Nat → Int) : Trial where
  X := mode.feed .x w.X
  Y := mode.feed .y w.Y
  Z := mode.feed .z w.Z
  gate := gate
  cs := cs.val
  g := fun _ => 0
  good := cs.property

theorem proper (c : w.v.Place) (u : w.v.Part) :
    0 ≤ Rounds.gap w.data c u ∧ (Rounds.gap w.data c u).natAbs < 2^w.B ∧ 0 ≤ w.mass c u :=
  w.good _ _ _ (w.v.A_lt c u) (w.v.B_lt c u) (w.v.T_lt c) (w.sound c u)

theorem last_width : w.point w.last = w.v := by
  unfold point Pattern.round last
  rw [Rounds.tau_last _ _ w.cap]

theorem data_eq (cs : Lanes) (mode : Mode) (gate : Nat → Int) (j : Nat) :
    (w.trial cs mode gate).data (w.point j) = w.data := rfl

def evaluator (live : w.Flag) : Rounds.Evaluator :=
  fun j cs a => Rounds.score w.data ((Rounds.h w.v.n,a)::cs)
    live (w.point (j+1)).multiplicity (w.point (j+1)).t

def history (live : w.Flag) (j : Nat) :=
  Rounds.history w.v.n w.B (w.evaluator live) j

theorem chosen (live : w.Flag) (j : Nat) :
    Rounds.Stage w.data live w.v.n j (w.history live j) := by
  apply Rounds.history_stage w.positive (fun c u => (w.proper c u).2.1)
  intro i _ ys _ _
  exact ⟨(w.point (i+1)).t,fun _ _ =>
    ⟨(w.point (i+1)).multiplicity,(w.point (i+1)).multiplicity_dvd,rfl⟩⟩

def selected (live : w.Flag) : Lanes := ⟨w.history live w.last,(w.chosen live w.last).good⟩

theorem uniform (live : w.Flag) (j : Nat) :
    Rounds.Uniform w.v.n j (w.history live j) :=
  Rounds.uniform _ w.positive _ _

theorem last_test (live : w.Flag) :
    Rounds.Uniform w.v.n w.last (w.selected live).val := w.uniform live w.last

end Pass
end MSSC.Edition2.Dense
