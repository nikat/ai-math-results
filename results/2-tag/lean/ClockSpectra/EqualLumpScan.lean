import ClockSpectra.EqualLumpSplit

/-! Compare the two halving invariants. The test never materializes
the successively doubled blocks. -/
namespace ClockSpectra.EqualLump
open Profile (Rules)
open DoubleLump

def check (u v : Int) : Bool :=
  if u = 0 ∧ v = 0 then false
  else if u%2 = 0 ∧ v%2 = 0 then check (u/2) (v/2)
  else decide (u%2 ≠ 0 ∧ v%2 ≠ 0)
termination_by u.natAbs + v.natAbs
decreasing_by omega

def scan (P : Rules) (f : Frame) (s : Order) (a : Rows) :=
  check (mark P f s a false) (mark P f s a true)

theorem scan_correct {P : Rules} {f : Frame} {s : Order} {a : Rows}
    (h : Valid P f) (t : Together P f s a) :
    if scan P f s a then Good P f else Bad P f := by
  have hl := lift_down t
  have hv := valid_down h s a
  rw [scan,check]
  split
  next hz => exact forever_bad h t (by simp [size,hz])
  next hz =>
    split
    next ha =>
      have hh : ∀ i, aligned P f s a i := by
        intro i;rw [mark_even h];cases i <;> omega
      have hn : Together P (down f s a) s (descend P f s a) :=
        fun i => descend_row h t i (hh i)
      have he (i) : mark P f s a i / 2 = mark P (down f s a) s (descend P f s a) i := by
        have := half_mark h t i (hh i);omega
      rw [he,he,←scan]
      have ih := scan_correct hv hn
      split at ih <;> rename_i e
      · rw [e];exact ih.up h.copy hl
      · simp only [e];exact ih.lift h.copy hl
    next ha =>
      split
      next hs =>
        have hs' := of_decide_eq_true hs
        apply Good.up _ h.copy hl
        refine split_good (s:=s) hv (fun i => descend_split h t i ?_) ?_
        · rw [mark_even h];cases i <;> omega
        · rw [down_E h,down_E h]
      next hs =>
        simp only [decide_eq_true_eq] at hs
        apply Bad.lift _ h.copy hl
        rw [←mark_even h,←mark_even h] at ha
        by_cases e : aligned P f s a false
        · have e' : ¬ aligned P f s a true := fun g => ha ⟨e,g⟩
          exact mixed_bad hv (descend_split h t true e') (descend_row h t false e)
        · have e' : aligned P f s a true := by
            rw [mark_even h] at e ⊢
            omega
          exact mixed_bad hv (descend_split h t false e) (descend_row h t true e')
termination_by size P f s a
decreasing_by
  have := shrink h t hh
  have hp : size P f s a ≠ 0 := by unfold size;omega
  omega
end ClockSpectra.EqualLump
