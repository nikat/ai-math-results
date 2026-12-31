import MSSC.PackGrowArray
import MSSC.PackAnswerWidth

/-! Signed contributions at arbitrary indices, with repetitions. The
functional specification uses the entire list. The RAM implementation
reads one record and changes one cell at a time. -/
namespace MSSC.Edition2.Scatter
open RAM RAM.Flow

def sum (xs : List (Nat × Int)) (j : Nat) : Int :=
  (xs.map fun e => if e.1 = j then e.2 else 0).sum

theorem sum_bound {xs : List (Nat × Int)} {w : Nat}
    (cap : ∀ x ∈ xs, x.2.natAbs ≤ 2^w) (j : Nat) :
    (sum xs j).natAbs ≤ xs.length*2^w := by
  apply Sparse.sum_magnitude _ (Nat.le_refl _)
  intro x h
  split
  · exact cap x h
  · exact Nat.zero_le _

def accum (m : Mem) (base L : Nat) (xs : List (Nat × Int)) : Mem :=
  fun j => if base ≤ j ∧ j < base+L then m j + sum xs (j-base) else m j

theorem at_index (m : Mem) (base : Nat) {L j : Nat} (xs : List (Nat × Int)) (lt : j < L) :
    accum m base L xs (base+j) = m (base+j) + sum xs j := by
  simp [accum,lt]

theorem away (m : Mem) (base L : Nat) (xs : List (Nat × Int)) {j : Nat}
    (h : j < base ∨ base+L ≤ j) : accum m base L xs j = m j :=
  ite_eq_right (by omega)

theorem empty (m : Mem) (base L : Nat) : accum m base L [] = m := by
  funext j
  simp [accum,sum]

theorem append_one (m : Mem) (base L : Nat) (xs : List (Nat × Int)) {x : Nat × Int}
    (ok : x.1 < L) : accum m base L (xs ++ [x]) =
      write (accum m base L xs) (base+x.1) (accum m base L xs (base+x.1) + x.2) := by
  funext j
  by_cases eq : j = base+x.1
  · subst j
    rw [write_same,at_index _ _ _ ok,at_index _ _ _ ok]
    simp [sum,Int.add_assoc]
  rw [write_other eq]
  by_cases h : base ≤ j ∧ j < base+L
  · have ne : x.1 ≠ j-base := by omega
    simp [accum,h,sum,ne]
  · simp [accum,h]

theorem change_one (m : Mem) (base L : Nat) {xs : List (Nat × Int)}
    (ok : ∀ x ∈ xs, x.1 < L) {t : Nat} (lt : t < xs.length) :
    let x := xs[t]?.getD (0,0)
    let a := accum m base L (xs.take t)
    accum m base L (xs.take (t+1)) = write a (base+x.1) (a (base+x.1) + x.2) := by
  rw [List.take_succ_eq_append_getElem lt,List.getElem?_eq_getElem lt]
  exact append_one m base L _ (x:=xs[t]) (ok _ (List.getElem_mem lt))

end MSSC.Edition2.Scatter
