import ClockSpectra.DoubleLumpInfinite
import ClockSpectra.DoubleLumpMixed
import ClockSpectra.DoubleLumpSplit

/-! Deciding the descent using only block lengths and spacings. -/
namespace ClockSpectra.DoubleLump
open Profile

def scan (e d : Vec) : Bool :=
  if height e d = 0 then false
  else if _h : d false%2=0 ∧ d true%2=0 then
    scan (nextE e) (nextD e d)
  else decide (d false%2=1 ∧ d true%2=1)
termination_by height e d
decreasing_by
  have hd : ∀ i, d i%2=0 := by intro i;cases i <;> simp [_h]
  have := height_step (e:=e) hd
  omega

theorem scan_correct {P : Rules} {f : Frame} {a : Vec} (hf : Valid P f) (hl : ∀ i, Lump P f i (a i)) :
    if scan (E P f) (D P f a) then Good P f else Bad P f := by
  have ht : Lift P f (next f a) := fun i => (hl i).data
  rw [scan]
  split
  next hz => exact infinite_bad hf hl hz
  next hz =>
    split
    next hd =>
      have hu : ∀ i, D P f a i%2=0 := by intro i;cases i <;> simp [hd]
      obtain ⟨b,hb,ed,ee⟩ := next_pair hf hl hu
      have ih := scan_correct (hf.next a) hb
      rw [ed,ee] at ih
      split at ih
      next he => rw [he]; exact Good.up ih hf.copy ht
      next he => rw [show scan _ _ = false from Bool.eq_false_iff.mpr he];exact Bad.lift ih hf.copy ht
    next hd =>
      split
      next he =>
        obtain ⟨hx,hy⟩ := of_decide_eq_true he
        apply Good.up _ hf.copy ht
        apply split_good (hf.next a)
        intro i
        exact next_split hf hl i (by cases i <;> assumption)
      next he =>
        simp only [decide_eq_true_eq] at he
        apply Bad.lift _ hf.copy ht
        by_cases h : D P f a false%2=0
        · obtain ⟨m,hm,_⟩ := next_lump hf hl false h
          exact mixed_bad (hf.next a) (next_split hf hl true (by omega)) hm
        · obtain ⟨m,hm,_⟩ := next_lump hf hl true (by omega)
          exact mixed_bad (hf.next a) (next_split hf hl false (by omega)) hm
termination_by height (E P f) (D P f a)
decreasing_by
  rw [ed,ee]
  have := height_step (e:=E P f) hu
  omega

end ClockSpectra.DoubleLump
