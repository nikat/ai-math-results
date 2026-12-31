import MSSC.CellReadout
import MSSC.CappedTrial

/-! A complete trial on a collection of open and closed cells. The
common event function can be any of the role encodings, and the prior
test can be a conjunction of all earlier coordinates. -/
namespace MSSC.Covering

open Mixed Select Joint

structure ProbeCell (n : Nat) where
  cuts : List (Cut n)
  opened : Bool
  masks : Nat → MapSpec n
  J : Index n

namespace ProbeCell
variable {n : Nat} (r : Roles)

abbrev Encode (n : Nat) := Index n → Index n → Index n → Event

def actualEvent (E : Encode n) (x : Cut n) :=
  let d := roleCut r x
  E d.2 (other d.1 d.2) d.1

def movedEvent (E : Encode n) (x : Moved n) := E x.L x.R x.T

def query (E : Encode n) (pre : Event → Bool) (p : Nat) (c : Choice) : Test n :=
  fun L R T => hit p c (E L R T) && pre (E L R T)

def originals (E : Encode n) (x : ProbeCell n) :=
  if x.opened then x.cuts.map (actualEvent r E) else []

def extras (E : Encode n) (i : Nat) (x : ProbeCell n) :=
  ((x.masks i).allMoves r x.cuts).map (movedEvent E)

def pool (cells : List (ProbeCell n)) (pre : Event → Bool)
    (events : ProbeCell n → List Event) : Pool :=
  let xs := cells.flatMap events
  ⟨xs.length,xs.filter pre⟩

theorem pool_count (cells : List (ProbeCell n)) (pre : Event → Bool)
    (events : ProbeCell n → List Event) (p : Nat) (c : Choice) :
    (applyDigit p c (pool cells pre events)).events.length =
      (cells.map fun x => ((events x).filter fun e => hit p c e && pre e).length).sum := by
  simp only [applyDigit,pool,List.filter_filter]
  induction cells with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih,List.map_cons,List.sum_cons]

variable (E : Encode n) (pre : Event → Bool) (p : Nat) (c : Choice)

def observe (x : ProbeCell n) :=
  readRow x.masks r x.cuts x.J (query E pre p c) x.opened

def trueHits (x : ProbeCell n) := trueCount r x.cuts (query E pre p c)

def reports (x : ProbeCell n) (i : Nat) := (x.masks i).reports r x.cuts (query E pre p c)

theorem originals_eq (x : ProbeCell n) :
    ((originals r E x).filter fun e => hit p c e && pre e).length =
      if (observe r E pre p c x).isOpen then trueHits r E pre p c x else 0 := by
  cases status : x.opened <;>
    simp only [originals,status,observe,readRow,↓reduceIte,
      List.filter_map,List.length_map,trueHits,trueCount,actual,query] <;> rfl

theorem extras_eq (x : ProbeCell n) (i : Nat) :
    ((extras r E i x).filter fun e => hit p c e && pre e).length = reports r E pre p c x i := by
  rw [extras,List.filter_map,List.length_map]
  rfl

variable (cells : List (ProbeCell n)) (last : Nat)

def originalPool := pool cells pre (originals r E)

def movingPool (i : Nat) := pool cells pre (extras r E i)

def future := (List.range last).map fun i => movingPool r E pre cells (i+1)

def Admissible : Prop :=
  ∀ x ∈ cells, ∀ i ≤ last, (x.masks i).Fits r x.cuts x.J

theorem probe_correct (h : Admissible r cells last) :
    DenseCorrect p c (originalPool r E pre cells) (movingPool r E pre cells 0)
      (future r E pre cells last) cells (observe r E pre p c)
      (trueHits r E pre p c) (reports r E pre p c) := by
  constructor
  · intro x hx
    have len : (future r E pre cells last).length = last := by simp [future]
    rw [len]
    exact readRow_exact _ _ _ _ _ _ _ (h x hx)
  · rw [originalPool,pool_count]
    exact congrArg List.sum (List.map_congr_left (fun x _ => originals_eq r E pre p c x))
  · intro i hi
    have eq :
        (movingPool r E pre cells 0 :: future r E pre cells last)[i] =
          movingPool r E pre cells i := by
      cases i with
      | zero => rfl
      | succ i => simp only [future,List.getElem_cons_succ,List.getElem_map,List.getElem_range]
    rw [eq,movingPool,pool_count]
    exact congrArg List.sum (List.map_congr_left (fun x _ => extras_eq r E pre p c x i))

theorem probe_score (D : Nat) (h : Admissible r cells last) :
    let g := originalPool r E pre cells
    let current := movingPool r E pre cells 0
    let more := future r E pre cells last
    Select.score p (Joint.flatten D (g :: current :: more)) c =
      denseScore D g current more cells (observe r E pre p c) :=
  denseScore_eq D (probe_correct r E pre p c cells last h)

theorem probe_winner (D B A m : Nat) (h : Admissible r cells last) :
    let g := originalPool r E pre cells
    let current := movingPool r E pre cells 0
    let more := future r E pre cells last
    denseChoice D B A m p g current more cells (observe r E pre p) =
      cappedChoose D B A m p g current more := by
  dsimp only
  rw [cappedChoose_eq]
  exact denseChoice_eq _ _ _ _ _ (fun d _ _ => ⟨_,_,probe_correct r E pre p d cells last h⟩)

end ProbeCell
end MSSC.Covering
