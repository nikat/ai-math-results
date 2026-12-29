import ClockSpectra.CriticalTerminalBase

/-! Opposite stripes and the two-dimensional constant-tail certificate. -/
namespace ClockSpectra.CriticalTerminal
open Profile Terminal
variable {P : Rules}

theorem planeVI {s : Bool} {d : Nat} (h : Shape P) (ht : parity (P 1) = true)
    (hp : Short P (prepend s (atom true true)) d) (hd : d ≤ 8) : Settled P .VI 9 := by
  have hl := lower h
  unfold Atomic at hl
  rw [ht] at hl
  have hall (a b : Bool) : Short P (prepend a (atom true b)) 9 := by
    have hd' := (Short.ofGen hl)
    cases b
    · cases a
      · rw [atom_false,show prepend false zero = zero by funext i; cases i <;> rfl]; exact Short.zero P 9
      · rw [atom_false]; exact hd'.mono (by decide)
    · by_cases he : s = a
      · subst a; exact hp.mono (by omega)
      · have eq : add (prepend s (atom true true)) (atom false true) =
            prepend a (atom true true) := by
          funext n
          cases n with
          | zero => exact (by decide : ∀ s a : Bool, s ≠ a → (s ^^ true) = a) _ _ he
          | succ n => simp [add,atom,prepend]
        rw [← eq]
        exact (hp.plus hd').mono (by omega)
  let m := prepend false (prepend false (atom true true))
  have hm : spectrum P m := by
    obtain ⟨w,_,hw⟩ := hall false true
    exact (spectrum_iff_length ..).mpr ⟨_, (length_with_eraser h.erase false
      (prepend false (atom true true)) (2*w.length)).mpr ⟨w.length,rfl,w,rfl,hw⟩⟩
  obtain ⟨c,hc,_⟩ := classification_three P
  have hc' := (hc m).mp hm
  have eq : c = .VI := by
    cases c
    · exact (Bool.false_ne_true (hc' 2).symm).elim
    · exact (Bool.false_ne_true (hc' 1).symm).elim
    · exact (Bool.false_ne_true (hc' 0).symm).elim
    · exact (Bool.false_ne_true (hc' 0).symm).elim
    · exact (Bool.false_ne_true (hc' 0).symm).elim
    · rfl
    · exact (Bool.false_ne_true (hc' 0).symm).elim
  subst c
  refine ⟨hc,fun k hk => ?_⟩
  have he : shift k = prepend (k 1) (atom true (k 2)) := by
    rw [mask_eq (shift k),(plane_iff true k).mp hk]
    rfl
  obtain ⟨u,hu,hv⟩ := hall (k 1) (k 2)
  rw [← he] at hv
  have ha := (length_with_eraser h.erase (k 0) (shift k) (2*u.length+(k 0).toNat)).mpr
    ⟨u.length,rfl,u,rfl,hv⟩
  rw [← mask_eq] at ha
  exact ⟨_,by cases k 0 <;> simp <;> omega,ha⟩

/-- A shear reproduced at every section rules out full projection. -/
theorem delay_case (h : Shape P) (ht : parity (P 1) = true)
    (hs : shear P (P 0) = true)
    (ho : ∀ x, (stripe x (P 0)).count 0 = 1) :
    Settled P .III 9 := by
  have hl := lower h
  unfold Atomic at hl
  rw [ht] at hl
  have hz : Realizes P (P 2) zero := by rw [h.erase]; exact realizes_nil P
  have sd (i : Fin 3) (x : Bool) : shear P (sweep P x (P i)) = shear P (P i) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · have aux (w : L) (hw : w.count 0 ≤ 1) : shear P (w.flatMap P) =
          (if w.count 0 = 1 then shear P (P 0) else false) := by
        induction w with
        | nil => rfl
        | cons j w ih =>
          rw [List.count_cons] at hw
          rw [List.flatMap_cons,shear_append,ih (by omega),List.count_cons]
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
          · simp at hw; simp [hw]
          · simp [shear_translates hl.2]
          · simp [shear_translates hz.2]
      rw [sweep_stripe,aux _ (by simp [ho]),ho]
      rfl
    · rw [nil_lower h,shear_translates hl.2]; rfl
    · rw [h.erase]; rfl
  have diag : Diagonal P := by
    intro x w y
    rw [sweep_stripe P x w]
    generalize stripe x w = u
    induction u generalizing y with
    | nil => rfl
    | cons i u ih =>
      rw [List.flatMap_cons,sweep_append,shear_append,sd,ih,shear_append]
  have hn : ¬FullProjection P := by
    intro hf
    have he : atom false true = (fun n => if n = 0 then true else false) := by
      funext n; cases n <;> rfl
    exact one_mark_delay hf diag 0 1 2 (by decide) hs (shear_translates hl.2)
      (shear_translates hz.2) hz.2 false (he ▸ hl.2)
  have hd : spectrum P (prepend false (atom false true)) :=
    (spectrum_iff_length ..).mpr ⟨2,(length_with_eraser h.erase ..).mpr
      ⟨1,rfl,[1],rfl,by simpa using hl⟩⟩
  apply lineCase (ν := false) h.erase (Short.ofGen hl)
  rintro m ⟨w,hw⟩
  have hm : spectrum P (prepend false m) :=
    (spectrum_iff_length ..).mpr ⟨2*w.length,(length_with_eraser h.erase ..).mpr
      ⟨w.length,rfl,w,rfl,hw⟩⟩
  rcases projection_or_low P with hf|hu|hu
  · exact (hn hf).elim
  · exact hu _ hm 0
  · exact (Bool.false_ne_true (hu _ hd 0)).elim


def oppositeClass (P : Rules) : Label :=
  if parity (P 1) then
    if parity (C P false) && parity (C P true) then .VI else .III
  else if parity (P 0) then .IV else .II

theorem opposite (h : Shape P) (hs : (stripe false (P 0)).count 0 = 1) :
    Settled P (oppositeClass P) 9 := by
  have ho (x : Bool) : (stripe x (P 0)).count 0 = 1 := by
    have ha := Binary.count_stripe 0 (P 0)
    rw [h.upper,hs] at ha
    cases x <;> omega
  have next (x y : Bool) : sweep P y (C P x) = C P false ∨ sweep P y (C P x) = C P true := by
    unfold C
    rw [sweep_stripe P x]
    obtain ⟨a,ha⟩ := step_one h (ho x)
    rw [ha]
    cases y ^^ a
    · exact Or.inl rfl
    · exact Or.inr rfl
  have realize (q : Bool) (hf : parity (C P false) = q) (ht : parity (C P true) = q) :
      Realizes P (P 0) (prepend (parity (P 0)) (atom true q)) := by
    have H := stable_two P _ _ _ hf ht (by
      rintro w (rfl|rfl) y <;> exact next _ _)
    have eq : atom true q = fun _ => q := by funext n; cases n <;> rfl
    rw [eq]
    refine realizes_iff.mpr ⟨rfl,fun x => ?_⟩
    exact H (C P x) (by cases x; exact Or.inl rfl; exact Or.inr rfl)
  have hl := lower h
  unfold Atomic at hl
  unfold oppositeClass
  cases ht : parity (P 1) with
  | false =>
    rw [ht,atom_false] at hl
    have eq (x) : parity (C P x) = parity (P 0) := by
      rw [C,sweep_stripe,lower_even h ht,ho]
      rfl
    have hr := realize _ (eq false) (eq true)
    cases ha : parity (P 0) with
    | false =>
      rw [ha,atom_false,show prepend false zero = zero by funext n; cases n <;> rfl] at hr
      exact all_silent h hr hl
    | true =>
      rw [ha,show prepend true (atom true true) = atom true true by
        funext n; match n with | 0 | 1 | _+2 => rfl] at hr
      apply uniform_line (ν := true) h.erase (Short.ofGen hr)
      intro i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      · exact atomic_of hr
      · unfold Atomic; rw [ht,atom_false]; exact hl
      · rw [h.erase]; exact atomic_nil P _
  | true =>
    rw [ht] at hl
    by_cases he : parity (C P false) = parity (C P true)
    · have hr := realize _ rfl he.symm
      cases hq : parity (C P false)
      · rw [← he,hq]
        rw [hq,atom_false] at hr
        apply uniform_line (ν := false) h.erase (Short.ofGen hl)
        intro i
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
        · exact hr
        · exact atomic_of hl
        · rw [h.erase]; exact atomic_nil P _
      · rw [← he,hq]
        rw [hq] at hr
        exact planeVI h ht (Short.ofGen hr) (by decide)
    · have hs : shear P (P 0) = true :=
        (by decide : ∀ a b : Bool, a ≠ b → (a ^^ b) = true) _ _ he
      have hn : (parity (C P false) && parity (C P true)) = false :=
        (by decide : ∀ a b : Bool, a ≠ b → (a && b) = false) _ _ he
      rw [hn]
      exact delay_case h ht hs ho

end ClockSpectra.CriticalTerminal
