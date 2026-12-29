import ClockSpectra.BinaryGrowth

/-! All binary tables with an erasing rule. -/
namespace ClockSpectra.Binary
variable {α : Type} [DecidableEq α] {P : Table α} {A B : α}

theorem count_stripe (i : α) (w : List α) :
    (stripe false w).count i + (stripe true w).count i = w.count i := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change (j :: stripe true w).count i + (stripe false w).count i = _
    rw [List.count_cons,List.count_cons]; omega

theorem shear_count (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B)
    (ha : parity (P A) = true) (hb : parity (P B) = false) (w : List α) :
    shear P w = decide (w.count A % 2 = 1) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have he : shear P (i :: w) = (parity (P i) ^^ shear P w) := by
      simp only [shear,sweep,Bool.false_eq_true,ite_false,ite_true,parity_append]
      exact (by decide : ∀ a b c : Bool, ((a ^^ c) ^^ b) = (a ^^ (b ^^ c))) _ _ _
    rw [he,ih]
    rcases c i with rfl|rfl
    · apply Bool.eq_iff_iff.mpr
      simp [ha]; omega
    · simp [hb,List.count_cons_of_ne ne.symm]

theorem first_nonzero {m : Mask} (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B)
    (ha : parity (P A) = true) (hb : parity (P B) = false)
    (hm : spectrum P m) (h : m 1 = true) :
    (P A).count A % 2 = 0 ∧ Bounded P [A] := by
  obtain ⟨s,hs⟩ := factor_two A B c hm h (shear_character P)
  obtain ⟨w,hw⟩ := hm
  have hp : parity (sweep P false w) = true := (hw.2 [false]).trans h
  have hz := shear_translates (realizes_step hw false).2
  rw [hs,hp,Bool.and_true] at hz
  have he := hs false [A]
  simp [sweep,hz,shear_count ne c ha hb] at he
  refine ⟨by omega,?_⟩
  apply (bounded_letters.mp hw.1) A
  apply Classical.byContradiction
  intro hn
  have aux (v : List α) (hv : A ∉ v) (x : Bool) : parity (sweep P x v) = false := by
    induction v generalizing x with
    | nil => rfl
    | cons i v ih =>
      simp only [List.mem_cons,not_or] at hv
      obtain ⟨hi,hv⟩ := hv
      have hi' := (c i).resolve_left (Ne.symm hi)
      cases x <;> simp [sweep,hi',parity_append,hb,ih hv]
  exact Bool.false_ne_true ((aux w hn false).symm.trans hp)

theorem erase_sweep (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B)
    (he : P B = []) (v : List α) :
    v.flatMap P = ((List.replicate (v.count A) A).flatMap P) := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    rcases c i with rfl|rfl
    · rw [List.count_cons_self,List.replicate_succ,List.flatMap_cons,List.flatMap_cons,ih]
    · rw [List.count_cons_of_ne ne.symm,List.flatMap_cons,he,List.nil_append,ih]

def erasing (P : Table α) (A : α) : Label :=
  if parity (P A) then
    if (P A).count A = 0 then .III
    else if (P A).count A = 2 then
      if (stripe false (P A)).count A = 1 then .IV else .III
    else .II
  else .II

private theorem erasing_certificate (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B)
    (he : P B = []) : HasClass P (erasing P A) ∧
      (erasing P A = .III → Realizes P (P A) pulse) ∧
      (erasing P A = .IV → Realizes P (P A) ones) := by
  have iii (h : Realizes P (P A) pulse) : HasClass P .III ∧
      (Label.III = .III → Realizes P (P A) pulse) ∧
      (Label.III = .IV → Realizes P (P A) ones) := ⟨classIII c h,fun _ => h,by intro e; contradiction⟩
  have iv (h : Realizes P (P A) ones) : HasClass P .IV ∧
      (Label.IV = .III → Realizes P (P A) pulse) ∧
      (Label.IV = .IV → Realizes P (P A) ones) := ⟨classIV c h,by intro e; contradiction,fun _ => h⟩
  have ii (h : HasClass P .II) : HasClass P .II ∧
      (Label.II = .III → Realizes P (P A) pulse) ∧
      (Label.II = .IV → Realizes P (P A) ones) := ⟨h,by intro e; contradiction,by intro e; contradiction⟩
  have hb : parity (P B) = false := by rw [he]; rfl
  have hp := pulse_of_zero (erased he)
  have hs (x) : sweep P x (P A) = (List.replicate ((stripe x (P A)).count A) A).flatMap P :=
    (sweep_stripe ..).trans (erase_sweep ne c he _)
  have hl := count_stripe A (P A)
  unfold erasing
  split
  next ha =>
    split
    next h0 =>
      apply iii
      refine realizes_iff.mpr ⟨ha,fun x => ?_⟩
      rw [hs,show (stripe x (P A)).count A = 0 by cases x <;> omega]
      exact realizes_nil P
    next h0 =>
      split
      next h2 =>
        split
        next h1 =>
          apply iv
          apply stable
          · intro x
            rw [hs,show (stripe x (P A)).count A = 1 by cases x <;> omega]
            simp
          · exact fun _ => ha.symm
        next h1 =>
          have hd (x) : sweep P x (P A ++ P A) = P A ++ P A := by
            rw [sweep_append,ha,hs,hs]
            have hl' : (stripe x (P A)).count A + (stripe (x ^^ true) (P A)).count A = 2 := by
              cases x <;> simp <;> omega
            revert hl'
            generalize (stripe x (P A)).count A = r
            generalize (stripe (x ^^ true) (P A)).count A = s
            intro e
            rcases (show r = 0 ∧ s = 2 ∨ r = 1 ∧ s = 1 ∨ r = 2 ∧ s = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
              simp [List.replicate_succ]
          have hz : Realizes P (P A ++ P A) zero :=
            stable _ hd _ (fun i => by simp [zero,parity_append])
          apply iii
          refine realizes_iff.mpr ⟨ha,fun x => ?_⟩
          rw [hs]
          rcases (show (stripe x (P A)).count A = 0 ∨ (stripe x (P A)).count A = 2 by
            cases x <;> omega) with hx|hx
          · rw [hx]; exact realizes_nil P
          · rw [hx]; simpa [List.replicate_succ] using
              (show Realizes P (P A ++ P A) (shift pulse) from hz)
      next h2 =>
        apply ii
        refine classII hp (fun m hm => Bool.eq_false_iff.mpr fun h => ?_)
        obtain ⟨hi,hb'⟩ := first_nonzero ne c ha hb hm h
        have := count_bound ne c hb' (by simp)
        omega
  next ha =>
    apply ii
    apply classII hp
    apply quiet
    intro i
    rcases c i with rfl|rfl
    · exact Bool.eq_false_iff.mpr ha
    · exact hb

theorem erasing_correct (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B)
    (he : P B = []) : HasClass P (erasing P A) :=
  (erasing_certificate ne c he).1

theorem erasing_witness (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B)
    (he : P B = []) :
    (erasing P A = .III → Realizes P (P A) pulse) ∧
    (erasing P A = .IV → Realizes P (P A) (fun _ => true)) :=
  (erasing_certificate ne c he).2

end ClockSpectra.Binary
