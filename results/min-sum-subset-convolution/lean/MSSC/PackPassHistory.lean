import MSSC.PackPassData

/-! Select a new filter for each set of live cells. Three cell
tables suffice for the closing test. At the last width the same
kernel multiplicity applies in every stage. -/
namespace MSSC.Edition2.Dense.Pass
open Block Contraction FloorFilter FloorFilter.Packed

variable {m d r : Nat} {p : Sheet m d r} (w : Pass p)

def unitTrial (cs : Lanes) (mode : Mode) := w.trial cs mode (fun _ => 1)
def value (live : w.Flag) (mode : Mode) :=
  (w.unitTrial (w.selected live) mode).corrected w.v .cell .z

def table (live : w.Flag) (mode : Mode) (c : w.v.Place) := w.value live mode c.val

def done (live : w.Flag) :=
  Rounds.closed live (w.table live .count) (w.table live .first) (w.table live .second) w.target

def rest (live : w.Flag) :=
  Rounds.nextLive live (w.table live .count) (w.table live .first) (w.table live .second) w.target

def gate (live : w.Flag) (j : Nat) : Int :=
  if h : j < w.v.cellCount then (if w.done live ⟨j,h⟩ then 1 else 0) else 0

def evidence (live : w.Flag) := w.trial (w.selected live) .final (w.gate live)

def term (live : w.Flag) (l : Leg) := (w.evidence live).corrected w.v .union l

theorem unit_mass (cs : Lanes) (j : Nat) (c : w.v.Place) (u : w.v.Part) :
    (w.unitTrial cs .count).mass (w.point j) c u = 1 := by
  change (1:Int)*1*(1*1) = 1
  decide

theorem closing (live : w.Flag) :
    Rounds.Closes w.data (w.selected live).val live w.v.multiplicity
      (w.table live .count) (w.table live .first) (w.table live .second) w.target := by
  refine ⟨fun c u => (w.proper c u).1,w.v.multiplicity_pos,?_,?_,?_,fun _ _ _ => rfl⟩
  · exact fun c _ => Trial.count_eq w.v (w.unitTrial (w.selected live) .count) c
      (fun u => by change (1:Int)*1*(1*1) = 1;decide)
  · intro c _
    apply Trial.corrected_X w.v (w.unitTrial (w.selected live) .first)
    intro u
    change (1:Int)*1*((w.X (w.v.A c u)).1*1) = _
    rw [Int.mul_one,Int.mul_one,Int.one_mul]
    rfl
  · intro c _
    apply Trial.corrected_Y w.v (w.unitTrial (w.selected live) .second)
    intro u
    change (1:Int)*1*(1*(w.Y (w.v.B c u)).1) = _
    rw [Int.mul_one,Int.one_mul,Int.one_mul]
    rfl

def live : Nat → w.Flag
  | 0 => fun _ => true
  | j+1 => w.rest (live j)

def stages := w.v.cellCount.log2+1
def result (l : Leg) (j : Nat) :=
  total w.stages fun i => w.term (w.live i.val) l j

theorem sweep : Rounds.Sweep w.data w.v.n w.stages w.live (fun i => w.done (w.live i))
    (fun i => (w.evidence (w.live i)).cs) :=
  ⟨fun _ => rfl,fun i _ => w.chosen (w.live i) w.last,
   fun i _ => ⟨_,_,_,_,_,w.closing (w.live i),rfl,rfl⟩⟩

theorem positive_result (l : Leg) (j : Nat) :
    0 ≤ w.result l j ∧ (0 < w.result l j ↔
      ∃ c u, Rounds.gap w.data c u = 0 ∧
        Trial.dest w.v .union l c u = j ∧ 0 < w.mass c u) := by
  apply Trial.positive_all w.v (fun i => w.evidence (w.live i)) .union l j w.data w.live
    (fun i => w.done (w.live i)) w.stages w.v.n w.sweep Nat.lt_log2_self
    (fun _ _ => rfl) _ w.mass (fun c u => (w.proper c u).2.2) (fun _ _ _ _ => rfl)
  intro i _ c
  exact dite_eq_left c.isLt

end MSSC.Edition2.Dense.Pass
