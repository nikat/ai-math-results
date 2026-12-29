import ClockSpectra.TerminalSimple

/-!
# Critical source above a terminal lower rule

The lower production T vanishes on both inputs. Write R for the upper
production. An expanded stripe with k upper indices has k surviving
factors after one more sweep. Only their local input bits matter.
-/
namespace ClockSpectra.CriticalTerminal
open Profile Terminal

structure Shape (P : Rules) : Prop where
  erase : P 2 = []
  lower : 0 ∉ P 1
  terminal : (P 1).count 1 = 0
  upper : (P 0).count 0 = 2

variable {P : Rules} {w : L}

def C (P : Rules) (x : Bool) := sweep P x (P 0)

theorem nil_lower (h : Shape P) (x : Bool) : sweep P x (P 1) = [] := by
  have hz := List.count_eq_zero.mp h.terminal
  have ho : Only 1 (P 1) := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact (h.lower hi).elim
    · exact .inl rfl
    · exact .inr rfl
  rw [section_pow h.erase ho,List.count_eq_zero.mpr (fun hx => hz (stripe_sub _ _ _ hx))]
  rfl

theorem lower (h : Shape P) : Atomic P false (P 1) := by
  refine realizes_iff.mpr ⟨rfl,fun x => ?_⟩
  rw [nil_lower h]
  exact realizes_nil P

theorem step_zero (h : Shape P) (hw : w.count 0 = 0) (x : Bool) :
    sweep P x (w.flatMap P) = [] := by
  induction w generalizing x with
  | nil => rfl
  | cons i u ih =>
    rw [List.count_cons] at hw
    rw [List.flatMap_cons,sweep_append,ih (by omega),List.append_nil]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · simp at hw
    · exact nil_lower h _
    · rw [h.erase]; rfl

theorem step_one (h : Shape P) (hw : w.count 0 = 1) :
    ∃ a : Bool, ∀ x, sweep P x (w.flatMap P) = C P (x ^^ a) := by
  induction w with
  | nil => simp at hw
  | cons i u ih =>
    rw [List.count_cons] at hw
    by_cases hi : i = 0
    · subst i
      refine ⟨false,fun x => ?_⟩
      simp at hw
      rw [List.flatMap_cons,sweep_append,step_zero h hw,List.append_nil,Bool.xor_false]
      rfl
    · simp [hi] at hw
      obtain ⟨a,ha⟩ := ih hw
      refine ⟨parity (P i) ^^ a,fun x => ?_⟩
      have he : sweep P x (P i) = [] := by
        rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
        · exact nil_lower h _
        · rw [h.erase]; rfl
      rw [List.flatMap_cons,sweep_append,he,List.nil_append,ha,Bool.xor_assoc]

theorem step_two (h : Shape P) (hw : w.count 0 = 2) :
    ∃ a b : Bool, ∀ x, sweep P x (w.flatMap P) = C P (x ^^ a) ++ C P (x ^^ b) := by
  induction w with
  | nil => simp at hw
  | cons i u ih =>
    rw [List.count_cons] at hw
    by_cases hi : i = 0
    · subst i
      simp at hw
      obtain ⟨a,ha⟩ := step_one h hw
      refine ⟨false,parity (P 0) ^^ a,fun x => ?_⟩
      rw [List.flatMap_cons,sweep_append,ha,Bool.xor_false,Bool.xor_assoc]
      rfl
    · simp [hi] at hw
      obtain ⟨a,b,ha⟩ := ih hw
      refine ⟨parity (P i) ^^ a,parity (P i) ^^ b,fun x => ?_⟩
      have he : sweep P x (P i) = [] := by
        rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
        · exact nil_lower h _
        · rw [h.erase]; rfl
      rw [List.flatMap_cons,sweep_append,he,List.nil_append,ha,Bool.xor_assoc,Bool.xor_assoc]

theorem lower_even (h : Shape P) (ht : parity (P 1) = false) (u : L) :
    parity (u.flatMap P) = (decide (u.count 0 % 2 = 1) && parity (P 0)) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.flatMap_cons,parity_append,ih,List.count_cons]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · cases parity (P 0) <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
    · simp [ht]
    · simp [h.erase]

theorem dead_atomic (P : Rules) (u : L) (h : ∀ x, sweep P x u = []) :
    Atomic P false u := by
  refine realizes_iff.mpr ⟨rfl,fun x => ?_⟩
  rw [h]
  exact realizes_nil P

theorem stable_two (P : Rules) (u v : L) (s : Bool) (hu : parity u = s)
    (hv : parity v = s) (h : ∀ w, w = u ∨ w = v → ∀ x, sweep P x w = u ∨ sweep P x w = v) :
    ∀ w, w = u ∨ w = v → Realizes P w (fun _ => s) := by
  intro w hw
  have pick (xs : List Bool) : run P w xs = u ∨ run P w xs = v := by
    induction xs generalizing w with
    | nil => exact hw
    | cons x xs ih => exact ih _ (h w hw x)
  refine ⟨⟨u.length + v.length,fun xs => ?_⟩,fun xs => ?_⟩
  · rcases pick xs with he|he <;> rw [he] <;> omega
  · rcases pick xs with he|he <;> rw [he] <;> assumption

theorem all_silent (h : Shape P) (hR : Realizes P (P 0) zero) (hT : Realizes P (P 1) zero) :
    Settled P .II 9 := by
  apply nullCase h.erase
  rintro m ⟨u,hu⟩
  suffices Realizes P (u.flatMap P) zero by rw [unique_mask hu this]; rfl
  clear hu
  induction u with
  | nil => exact realizes_nil P
  | cons i u ih =>
    have hi : Realizes P (P i) zero := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      · exact hR
      · exact hT
      · rw [h.erase]; exact realizes_nil P
    rw [List.flatMap_cons]
    exact realizes_add hi ih

end ClockSpectra.CriticalTerminal
