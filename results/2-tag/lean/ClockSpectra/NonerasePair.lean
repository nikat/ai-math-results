import ClockSpectra.Nonerase
import ClockSpectra.TerminalOne

/-! A closed pair of length-two productions and one unrestricted source. -/
namespace ClockSpectra.NonErase
open Profile Terminal
variable {P : Rules} {e : Letter}

def pairTest (P : Rules) (e : Letter) : Bool :=
  (Prune.letters 3).all fun i => decide (i = e ∨ ((P i).length = 2 ∧ e ∉ P i))

theorem pairTest_iff : pairTest P e = true ↔ ∀ i, i ≠ e → (P i).length = 2 ∧ e ∉ P i := by
  simp only [pairTest,List.all_eq_true,Prune.mem_letters,forall_const,decide_eq_true_eq]
  exact ⟨fun h i hi => (h i).resolve_left hi,
    fun h i => by by_cases he : i = e; exact .inl he; exact .inr (h i he)⟩

def sourceClass (P : Rules) (e : Letter) : Label :=
  if parity (P e) = true ∧ e ∉ P e then .III else .II

theorem source_pulse (he : pairTest P e = true) {i : Fin 3} (hi : i ≠ e) :
    Realizes P (P i) zero := by
  have h := pairTest_iff.mp he
  exact core_zero (S := fun j => j ≠ e) (fun j hj =>
    ⟨(h j hj).1,fun k hk heq => (h j hj).2 (heq ▸ hk)⟩) hi

theorem pulse_lower (he : Realizes P (P e) pulse) {m : Mask} (hm : space .III m) :
    spectrum P m := by
    have hp : spectrum P pulse := ⟨_,he⟩
    have hd : spectrum P (prepend false pulse) := by
      refine ⟨[e,e],realizes_iff.mpr ⟨by simp [prepend],fun x => ?_⟩⟩
      cases x <;> simpa [sweep] using
        (show Realizes P (P e) (shift (prepend false pulse)) from he)
    cases h₀ : m 0 <;> cases h₁ : m 1
    · rw [show m = zero by funext i; match i with
          | 0 => exact h₀
          | 1 => exact h₁
          | i+2 => exact hm i]
      exact spectrum_zero P
    · rw [show m = prepend false pulse by funext i; match i with
          | 0 => exact h₀
          | 1 => exact h₁
          | i+2 => exact hm i]
      exact hd
    · rw [show m = pulse by funext i; match i with
          | 0 => exact h₀
          | 1 => exact h₁
          | i+2 => exact hm i]
      exact hp
    · rw [show m = add pulse (prepend false pulse) by funext i; match i with
          | 0 => exact h₀
          | 1 => exact h₁
          | i+2 => exact hm i]
      exact spectrum_add hp hd

theorem pulse_table (hs : ∀ i, Atomic P false (P i))
    (he : Realizes P (P e) pulse) : HasClass P .III := by
  intro m
  constructor
  · rintro ⟨w,hw⟩
    have hx := realizes_step hw false
    rw [sweep_stripe] at hx
    have ht := unique_mask hx (atomic_all hs _)
    intro n
    exact congrFun ht (n+1)
  · exact pulse_lower he

theorem source_active (he : pairTest P e = true) (ha : parity (P e) = true)
    (hn : e ∉ P e) : HasClass P .III := by
  have aux (u : List Letter) (hu : e ∉ u) : Realizes P (u.flatMap P) zero := by
    induction u with
    | nil => exact realizes_nil P
    | cons i u ih =>
      simp only [List.mem_cons,not_or] at hu
      exact realizes_add (source_pulse he (Ne.symm hu.1)) (ih hu.2)
  have hp : Realizes P (P e) pulse := by
    refine realizes_iff.mpr ⟨ha,fun x => ?_⟩
    rw [sweep_stripe]
    exact aux _ (fun h => hn (stripe_sub _ _ _ h))
  apply pulse_table _ hp
  intro i
  by_cases h : i = e
  · rw [h]
    exact atomic_of (a := true) hp
  · apply atomic_of (a := false)
    rw [atom_false]
    exact source_pulse he h

theorem source_count (ht : pairTest P e = true) (ha : parity (P e) = true)
    (hb : Bounded P [e]) : (P e).count e ≤ 1 := by
  apply Nat.le_of_not_gt
  intro h2
  have hl : 3 ≤ (P e).length := by
    have := List.count_le_length (a := e) (l := P e)
    simp [parity] at ha; omega
  have hd : Prune.Drift P (fun _ => 1) (Prune.mark e) := by
    intro i
    have aux (w : List Letter) : Prune.mass (fun _ => 1) w = w.length := by
      induction w <;> simp_all [Prune.mass,Nat.add_comm]
    simp only [Prune.applyM,Prune.mark_mass,aux]
    by_cases he : i = e
    · subst i; simp [Prune.mark]; omega
    · simp [Prune.mark,he,(pairTest_iff.mp ht i he).1]
  exact Prune.drift_unbounded hd (C := 1) (fun _ => Nat.le_refl _) (i := e) (by simp [Prune.mark]) hb

theorem source_correct (he : pairTest P e = true) : HasClass P (sourceClass P e) := by
  unfold sourceClass
  split
  next h => exact source_active he h.1 h.2
  next h =>
    obtain ⟨i,hi⟩ : ∃ i : Letter, i ≠ e := (by decide : ∀ e : Letter, ∃ i : Letter, i ≠ e) e
    have h₀ (j) (hj : j ≠ e) : parity (P j) = false := (source_pulse he hj).2 []
    apply Binary.classII (Binary.pulse_of_zero (source_pulse he hi))
    intro m hm
    obtain ⟨w,hw⟩ := hm
    have hch := realizes_step hw false
    rw [sweep_stripe] at hch
    have hp : parity ((stripe false w).flatMap P) = m 1 := hch.2 []
    rw [count_eval (parity_character P) h₀] at hp
    apply Bool.eq_false_iff.mpr
    intro h1
    rw [h1] at hp
    obtain ⟨ha,hodd⟩ := Bool.and_eq_true_iff.mp hp
    have hpos := List.count_pos_iff.mp (show 0 < (stripe false w).count e by
      have := of_decide_eq_true hodd; omega)
    have hmem : e ∈ w := stripe_sub _ _ _ hpos
    have hc := source_count he ha (bounded_letters.mp hw.1 _ hmem)
    have hn : e ∈ P e := Classical.byContradiction fun hn => h ⟨ha,hn⟩
    have hcount : (P e).count e = 1 := by have := List.count_pos_iff.mpr hn; omega
    have hgen (j) : shear P (P j) = parity (P j) := by
      by_cases ht : j = e
      · rw [ht,show shear P (P e) = transfer P parity (P e) from rfl,
          transfer_eval (parity_character P),count_eval (parity_character P) h₀,hcount]
        simp
      · exact (shear_translates (source_pulse he ht).2).trans (h₀ j ht).symm
    have hh := (shear_character P).ext_sweep (parity_character P) hgen false w
    rw [shear_translates (realizes_step hw false).2] at hh
    exact Bool.false_ne_true (hh.trans ((hw.2 [false]).trans h1))

end ClockSpectra.NonErase
