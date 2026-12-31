import MSSC.ArchivePlace
import MSSC.ArchiveBasis

/-! A lookup by label identifies a prefix sum. The address of an
occurrence can be computed from the list position alone even for
labels without decidable equality. -/
namespace MSSC.RAM.Flow.ArchiveK

variable {α : Type} (width : α → Nat) (start : Nat) (xs : List α)

def positionAt (j : Nat) := start + ((xs.take j).map width).sum

noncomputable def position (x : α) : Nat := by
  classical
  exact positionAt width start xs (xs.idxOf x)

theorem position_at (nd : xs.Nodup) (j : Nat) (hj : j < xs.length) :
    position width start xs xs[j] = positionAt width start xs j := by
  classical
  rw [position,nd.idxOf_getElem j hj]

theorem position_step (j : Nat) (hj : j < xs.length) :
    positionAt width start xs (j+1) = positionAt width start xs j + width xs[j] := by
  rw [positionAt,positionAt,List.take_add_one,List.getElem?_eq_getElem hj,List.map_append,List.sum_append]
  simp [Nat.add_assoc]

theorem position_mono {j k : Nat} (le : j ≤ k) (hk : k ≤ xs.length) :
    positionAt width start xs j ≤ positionAt width start xs k := by
  induction k with
  | zero => rw [Nat.eq_zero_of_le_zero le]; exact Nat.le_refl _
  | succ k ih =>
    by_cases h : j = k+1
    · exact Nat.le_of_eq (congrArg _ h)
    rw [position_step width start xs k hk]
    exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_add_right ..)

theorem position_bounds (nd : xs.Nodup) {x : α} (hx : x ∈ xs) :
    start ≤ position width start xs x ∧
    position width start xs x + width x ≤ start + (xs.map width).sum := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  rw [position_at width start xs nd j hj,←position_step width start xs j hj]
  have le := position_mono width start xs (j:=j+1) hj (Nat.le_refl _)
  simpa only [positionAt,List.take_length] using And.intro
    (Nat.le_add_right start (((xs.take j).map width).sum)) le

theorem position_order (nd : xs.Nodup) :
    xs.Pairwise fun x y => position width start xs x + width x ≤ position width start xs y := by
  rw [List.pairwise_iff_getElem]
  intro j k hj hk h
  rw [position_at width start xs nd j hj,position_at width start xs nd k hk,
    ←position_step width start xs j hj]
  exact position_mono width start xs h (Nat.le_of_lt hk)

end MSSC.RAM.Flow.ArchiveK
