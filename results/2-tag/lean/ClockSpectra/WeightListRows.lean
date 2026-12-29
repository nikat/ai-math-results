import ClockSpectra.WeightList
import ClockSpectra.PumpList

/-!
Finite enumeration by exact row mass. A word of mass n has length at
most n, since each of the five vectors is positive. The search decreases
the fuel and subtracts the weight of the first letter.
-/
namespace ClockSpectra.WeightList
open Profile Pump

def rows (v : Vector) : Nat → Nat → List W
  | _, 0 => [[]]
  | 0, _+1 => []
  | k+1, n+1 => (Prune.letters 3).flatMap fun i =>
      if atIndex v i ≤ n+1 then (rows v k (n+1 - atIndex v i)).map (i :: ·)
      else []

theorem positive {v : Vector} (hv : v ∈ weights) (i : Letter) : 0 < atIndex v i := by
  simp [weights] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl <;> rcases three i with rfl|rfl|rfl <;> decide

theorem rows_mem {v : Vector} (hv : v ∈ weights) (w : W) (k n : Nat)
    (hm : Prune.mass (atIndex v) w = n) (hk : n ≤ k) : w ∈ rows v k n := by
  induction w generalizing k n with
  | nil =>
    rw [Prune.mass] at hm
    rw [← hm,rows]
    simp
  | cons i w ih =>
    have hp := positive hv i
    rw [Prune.mass] at hm
    cases n with
    | zero => omega
    | succ n =>
      cases k with
      | zero => omega
      | succ k =>
        rw [rows]
        apply List.mem_flatMap.mpr
        refine ⟨i,Prune.mem_letters i,?_⟩
        rw [ite_eq_left (by omega : atIndex v i ≤ n+1)]
        exact List.mem_map.mpr ⟨w,ih k _ (by omega) (by omega),rfl⟩

def choices (v : Vector) (i : Letter) : List W :=
  rows v (2*atIndex v i) (2*atIndex v i)

def candidates (v : Vector) : List Triple :=
  (choices v 0).flatMap fun a => (choices v 1).flatMap fun b =>
    (choices v 2).map fun c => (a,b,c)

def tables (v : Vector) : List Triple :=
  (candidates v).filter fun t => connected (table t)

theorem tables_mem {v : Vector} (hv : v ∈ weights) {P : Rules}
    (hc : connected P = true)
    (he : ∀ k, Prune.mass (atIndex v) (P k) = 2 * atIndex v k) : raw P ∈ tables v := by
  have hr (k) : P k ∈ choices v k := rows_mem hv _ _ _ (he k) (Nat.le_refl _)
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr ⟨_,hr 0,List.mem_flatMap.mpr ⟨_,hr 1,
    List.mem_map.mpr ⟨_,hr 2,rfl⟩⟩⟩,by rw [raw_spec]; exact hc⟩

theorem finite {P : Rules} (h : Decision.Residual P) (hc : connected P = true) :
    ∃ i j : Letter, ∃ v ∈ weights, raw (NonErase.normalize P (i,j)) ∈ tables v := by
  obtain ⟨i,j,v,hv,hc',he⟩ := complete h hc
  exact ⟨i,j,v,hv,tables_mem hv hc' he⟩

end ClockSpectra.WeightList
