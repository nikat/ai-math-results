import ClockSpectra.PeriodTableDepth

/-!
# Executable uniform shift table

The grade proof and the physical bound are used only for termination.
The search starts at depth two, and tests all three productions at the
same depth. Each successful row has a verified tail shift in thirds.
-/
namespace ClockSpectra.PeriodTable
open Profile Same

def Ready (P : Rules) (hb : ∀ i, Bounded P (P i)) (d : Nat) : Bool :=
  (List.finRange 3).all fun i =>
    (blocks d).all fun x => (row P (P i) (hb i) x.val).isSome

theorem ready_correct {P : Rules} {hb : ∀ i, Bounded P (P i)} {d : Nat} :
    Ready P hb d = true ↔
      ∀ i, ∀ x : Block d, (row P (P i) (hb i) x.val).isSome = true := by
  unfold Ready
  simp only [List.all_eq_true,List.mem_finRange,mem_blocks,true_implies]

theorem ready_exists {P : Rules} (hb : ∀ i, Bounded P (P i))
    (hg : ∀ i, ThirdGrade (op P true (P i))) : ∃ n, Ready P hb (n+2) = true := by
  obtain ⟨a,ha⟩ := row_exists (hb 0) (hg 0)
  obtain ⟨b,hb'⟩ := row_exists (hb 1) (hg 1)
  obtain ⟨c,hc⟩ := row_exists (hb 2) (hg 2)
  refine ⟨max a (max b c),ready_correct.mpr ?_⟩
  intro i x
  have hx := x.property
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact ha _ (by omega)
  · exact hb' _ (by omega)
  · exact hc _ (by omega)

def build3 (P : Rules) (hb : ∀ i, Bounded P (P i))
    (hg : ∀ i, ThirdGrade (op P true (P i))) : ShiftChart P :=
  let k := NonErase.seek _ (ready_exists hb hg)
  { Tq := T3
    Tq_zero := T3_zero
    Tq_add := T3_add
    Tq_faithful := T3_faithful
    d := k.val + 2
    deep := by omega
    out := fun i x => ⟨output P (P i) x.val,(output_length ..).trans x.property⟩
    offset := fun i x => (row P (P i) (hb i) x.val).getD 0
    spec := fun i x p => row_spec P (P i) (hb i) x.val (ready_correct.mp k.property i x) p }

def build (P : Rules) (hb : ∀ i, Bounded P (P i))
    (hg : ∀ i, ∃ j, Grade (op P true (P i)) j) : ShiftChart P :=
  build3 P hb fun i => by obtain ⟨_,h⟩ := hg i;exact ThirdGrade.integral h

end ClockSpectra.PeriodTable


