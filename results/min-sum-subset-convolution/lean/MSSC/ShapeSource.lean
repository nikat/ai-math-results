import MSSC.ShapeScan
import MSSC.ChooseHeader
import MSSC.ChooseLayers

/-! A slice header supplies the number of coordinates, the final
quota, and an optional extra test. Both the source and the destination
have three cells per header. -/
namespace MSSC.RAM.Flow.ShapeK
open Covering Covering.Quota

variable {n H W a b r x y N : Nat} {m t : Mem} {F C D : Index n}
  {is : List (Fin n)}

variable {p : Part n} {ps : List (Part n)} {test : Part n → Nat}
  {over bad side : Bool}

def span (ps : List (Part n)) := 3*ps.length + (coordinates ps).length

@[simp] theorem span_cons (p : Part n) (ps : List (Part n)) :
    span (p::ps) = 3+p.positions.length+span ps := by
  unfold span coordinates
  rw [List.length_cons,List.flatMap_cons,List.length_append]
  omega

def Source (m : Mem) (a : Nat) (test : Part n → Nat) : List (Part n) → Prop
  | [] => True
  | p::ps => m a = p.positions.length ∧ m (a+1) = p.quota ∧ m (a+2) = test p ∧
      QuotaK.Tape m (a+3) (weights p.positions) ∧ Source m (a+3+p.positions.length) test ps

theorem Source.change (src : Source m a test ps)
    (same : ∀ j, a ≤ j → j < a+span ps → t j = m j) : Source t a test ps := by
  induction ps generalizing a with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨len,hq,ht,tape,tail⟩ := src
    rw [span_cons] at same
    exact ⟨(same _ (by omega) (by omega)).trans len,(same _ (by omega) (by omega)).trans hq,
      (same _ (by omega) (by omega)).trans ht,QuotaK.tape_congr tape (fun j hj top =>
        same _ (by omega) (by rw [weights,List.length_map] at top; omega)),
      ih tail (fun j hj top => same _ (by omega) (by omega))⟩

def reduced (F C : Index n) (ps : List (Part n)) :=
  (ps.map (Part.remaining C (bitsOf F))).map Part.piece

def common (j : Nat) := j < 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 26 ∨ 27 < j

instance (j : Nat) : Decidable (common j) := by unfold common; infer_instance

def Preserve (b L : Nat) (m t : Mem) :=
  ∀ j, common j → j < b ∨ b+L ≤ j → t j = m j

structure Cursor (m : Mem) (a b N : Nat) (F C D : Index n) (over bad : Bool) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  two : m 10 = 2
  free : m 4 = F.val
  base : m 5 = C.val
  extra : m 6 = D.val
  error : m 7 = if over then 1 else 0
  flag : m 22 = if bad then 1 else 0
  left : m 24 = N
  src : m 21 = a
  dst : m 25 = b

def Fits (test : Part n → Nat) (p : Part n) :=
  p.positions.length ≤ n ∧ p.quota ≤ n+1 ∧ test p ≤ n+1

theorem cells_cons (F C : Index n) (p : Part n) (ps : List (Part n)) :
    QuotaK.cells (reduced F C (p::ps)) =
      3+(p.positions.filter (bitsOf F)).length+QuotaK.cells (reduced F C ps) := by
  unfold reduced QuotaK.cells
  simp only [List.map_cons,List.length_cons,width_cons,Part.piece,Part.remaining,weights,List.length_map]
  omega

theorem cells_le (F C : Index n) (ps : List (Part n)) :
    QuotaK.cells (reduced F C ps) ≤ span ps := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [cells_cons,span_cons]
    have := List.length_filter_le (bitsOf F) p.positions
    omega

end MSSC.RAM.Flow.ShapeK
