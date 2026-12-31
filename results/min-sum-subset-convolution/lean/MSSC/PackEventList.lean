import MSSC.PackEventPivot

/-! A list of moving occurrences with no quotient by equal masks.
Each occurrence retains both its address and its cut. -/
namespace MSSC.Edition2.Dense.Trial
open Block FloorFilter FloorFilter.Packed Pack

variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p) (t : Trial)

abbrev Occ (v : Pattern p) := v.Place × v.Address × v.Part

def occurrences :=
  cross (List.finRange v.cellCount) (cross (List.finRange (2^v.t)) (List.finRange v.cutCount))

def moves (z : Occ v) := decide (v.active z.1 z.2.1 ∧ v.maskMotion z.1 z.2.1.val ≠ 0)

def tagEvent (z : Occ v) : Tags.Event :=
  (t.event v z.1 z.2.1 z.2.2).event (v.maskMotion z.1 z.2.1.val).log2

def events : List Tags.Event :=
  ((occurrences v).filter (moves v)).map (tagEvent v t)

theorem events_last : ∀ e ∈ t.events v, e.last < v.n := by
  intro e he
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  exact top_lt v z.1 z.2.1 (of_decide_eq_true (List.mem_filter.mp hz).2).2

theorem occurrences_total (f : v.Place → v.Address → v.Part → Int) :
    accum (occurrences v) (fun z => f z.1 z.2.1 z.2.2) =
      total v.cellCount fun c => total (2^v.t) fun a => total v.cutCount (f c a) := by
  rw [occurrences,accum_product _ _ (fun c (z : v.Address × v.Part) => f c z.1 z.2)]
  exact accum_congr fun c _ => accum_product _ _ (f c)

theorem events_sum (f : Tags.Event → Int) :
    accum (t.events v) f = total v.cellCount fun c => total (2^v.t) fun a =>
      total v.cutCount fun u =>
        if v.active c a ∧ v.maskMotion c a.val ≠ 0 then
          f ((t.event v c a u).event (v.maskMotion c a.val).log2) else 0 := by
  rw [← occurrences_total v (fun c a u =>
    if v.active c a ∧ v.maskMotion c a.val ≠ 0 then
      f ((t.event v c a u).event (v.maskMotion c a.val).log2) else 0)]
  unfold events
  generalize occurrences v = xs
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rw [List.filter_cons,accum_cons]
    by_cases h : v.active z.1 z.2.1 ∧ v.maskMotion z.1 z.2.1.val ≠ 0
    · rw [ite_eq_left (show moves v z = true from decide_eq_true h),List.map_cons,
        accum_cons,ih,ite_eq_left h]
      rfl
    · rw [ite_eq_right (show ¬ moves v z = true from fun q => h (of_decide_eq_true q)),
        ih,ite_eq_right h,Int.zero_add]

end MSSC.Edition2.Dense.Trial
