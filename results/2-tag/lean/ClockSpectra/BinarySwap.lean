import ClockSpectra.BinaryEven

/-! The short source A → B. Two integer linear forms suffice to isolate
the only irreducible critical case. -/
namespace ClockSpectra.Binary
variable {α : Type} [DecidableEq α] {P : Table α} {A B : α}

theorem pulse_counts (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B) (ha : parity (P A) = true)
    (hb : parity (P B) = false) (hp : spectrum P pulse) :
    (P B).count A % 2 = 0 ∧ (P B).count B % 2 = 0 ∧
      Bounded P [B] ∧ (P B).count B ≤ 2 := by
  obtain ⟨w,hw⟩ := hp
  have he {k : Mask} {v : List α} (h : Realizes P v k) : v.count A % 2 = 0 := by
    have := shear_translates h.2
    rw [shear_count ne c ha hb] at this
    simp at this
    omega
  have hew := he hw
  have hl : w.length % 2 = 1 := of_decide_eq_true (hw.2 [])
  have hwB : w.count B % 2 = 1 := by have := decompose ne c w; omega
  have hb' := bounded_letters.mp hw.1 B (List.count_pos_iff.mp (by omega))
  have ha' := clock_count ne c P w A
  have ha'' := congrArg (fun j : Nat => j % 2) ha'
  change ((sweep P false w).count A + (sweep P true w).count A) % 2 =
      (w.count A * (P A).count A + w.count B * (P B).count A) % 2 at ha''
  rw [Nat.add_mod,he (realizes_step hw false),he (realizes_step hw true),
      Nat.add_mod (w.count A * _),Nat.mul_mod,Nat.mul_mod (w.count B),hew,hwB] at ha''
  simp at ha''
  have hg := decompose ne c (P B)
  simp [parity] at hb
  exact ⟨by omega, by omega, hb', count_bound ne.symm (fun i => (c i).symm) hb' (by simp)⟩

omit [DecidableEq α] in
theorem no_descent (hn : ∀ i, P i ≠ []) (f : List α → Nat)
    (down : ∀ w, w ≠ [] → f (sweep P false w) + f (sweep P true w) < 2*f w) :
    HasClass P .I := by
  have nonempty (w : List α) (x : Bool) (h : w ≠ []) (he : parity w = false) :
      sweep P x w ≠ [] := by
    cases w with
    | nil => contradiction
    | cons i w =>
      cases x with
      | false => simp [sweep,hn]
      | true =>
        cases w with
        | nil => simp at he
        | cons j v => simp [sweep,hn]
  have absurd (w : List α) (h : w ≠ []) (hh : Realizes P w zero) : False := by
    generalize ht : f w = t
    induction t using Nat.strongRecOn generalizing w with
    | ind t ih =>
      have he : parity w = false := hh.2 []
      have hi := down w h
      by_cases h₀ : f (sweep P false w) < t
      · exact ih _ h₀ _ (nonempty w false h he) (realizes_step hh false) rfl
      · exact ih (f (sweep P true w)) (by omega) _ (nonempty w true h he) (realizes_step hh true) rfl
  apply classI
  rintro ⟨w,hw⟩
  have hwne := pulse_word hw
  cases w with
  | nil => contradiction
  | cons i w =>
    exact absurd _ (show sweep P false (i :: w) ≠ [] by simp [sweep,hn])
      (realizes_step hw false)

omit [DecidableEq α] in
theorem no_ascent (f : List α → Nat) (C : Nat)
    (hC : ∀ w, f w ≤ C*w.length) (pos : f [] = 0)
    (up : ∀ w, w ≠ [] → 2*f w < f (sweep P false w) + f (sweep P true w)) :
    HasClass P .I := by
  apply classI
  rintro ⟨w,hw⟩
  have hwne := pulse_word hw
  obtain ⟨M,hM⟩ := hw.1
  suffices ∀ k, C*M < f w + k → False from this (C*M+1) (by omega)
  intro k
  clear hw
  induction k generalizing w with
  | zero =>
    have := Nat.le_trans (hC w) (Nat.mul_le_mul_left C (show w.length ≤ M from hM []))
    omega
  | succ k ih =>
    intro hk
    have hh := up w hwne
    obtain ⟨x,hx⟩ : ∃ x, f w < f (sweep P x w) := by
      by_cases h : f w < f (sweep P false w)
      · exact ⟨false,h⟩
      · exact ⟨true,by omega⟩
    exact ih (sweep P x w) (by intro he; rw [he,pos] at hx; omega)
      (fun xs => hM (x :: xs)) (by omega)

omit [DecidableEq α] in
theorem critical_swap (c : ∀ i, i = A ∨ i = B) (ha : P A = [B])
    (hb : P B = [A,A,A,A]) : HasClass P .III := by
  let orbit := fun w => w = [A,A,A,A] ∨ w = [B,B]
  have step (w : List α) (h : orbit w) (x) : orbit (sweep P x w) := by
    rcases h with rfl|rfl <;> cases x <;> simp [orbit,sweep,ha,hb]
  have all (w : List α) (h : orbit w) (xs) : orbit (run P w xs) := by
    induction xs generalizing w with
    | nil => exact h
    | cons x xs ih => exact ih _ (step w h x)
  have hz : Realizes P (P B) zero := by
    have h : orbit (P B) := Or.inl hb
    refine ⟨⟨4,fun xs => ?_⟩,fun xs => ?_⟩
    · rcases all _ h xs with h'|h' <;> simp [h']
    · rcases all _ h xs with h'|h' <;> simp [h',zero]
  apply classIII c
  rw [ha]
  refine realizes_iff.mpr ⟨rfl,fun x => ?_⟩
  cases x
  · simpa [sweep] using (show Realizes P (P B) (shift pulse) from hz)
  · exact realizes_nil P

theorem cross_case (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B)
    (ha : P A = [B]) (hb : parity (P B) = false) (hn : P B ≠ []) (hp : P B ≠ [B,B]) :
    HasClass P (if P B = [A,A,A,A] then .III else .I) := by
  split
  next h => exact critical_swap c ha h
  next h =>
    by_cases hh : spectrum P pulse
    case neg => exact classI hh
    obtain ⟨ha',hb',_,hb''⟩ := pulse_counts ne c (by simp [ha]) hb hh
    have h₀ := decompose ne c (P B)
    have hlen : (P B).length ≠ 0 := fun h => hn (List.length_eq_zero_iff.mp h)
    have hp' : (P B).count A ≠ 0 := by
      intro hm
      apply hp
      exact pair_of_sole _ (by omega) (fun i hi => (c i).resolve_left (by
        intro e; exact List.count_eq_zero.mp hm (e ▸ hi)))
    have h' : (P B).count B = 0 → (P B).count A ≠ 4 := by
      intro hz h4
      apply h
      have hs : ∀ i ∈ P B, i = A := by
        intro i hi
        exact (c i).resolve_right (by intro e; exact List.count_eq_zero.mp hz (e ▸ hi))
      rw [List.eq_replicate_of_mem hs,show (P B).length = 4 by omega]
      rfl
    have sa (w : List α) :
        (sweep P false w).count A + (sweep P true w).count A = w.count B * (P B).count A := by
      simpa [ha,List.count_cons_of_ne ne.symm] using clock_count ne c P w A
    have sb (w : List α) :
        (sweep P false w).count B + (sweep P true w).count B =
          w.count A + w.count B * (P B).count B := by
      simpa [ha] using clock_count ne c P w B
    by_cases hsmall : (P B).count A + 2 * (P B).count B < 4
    · apply no_descent (P := P) (fun i => ?_) (fun w => 3 * w.count A + 5 * w.count B)
      · intro w hw
        have ha1 := sa w
        have hb1 := sb w
        rw [show (P B).count A = 2 by omega] at ha1
        rw [show (P B).count B = 0 by omega,Nat.mul_zero] at hb1
        have := List.length_pos_iff.mpr hw
        have := decompose ne c w
        omega
      · rcases c i with rfl|rfl
        · simp [ha]
        · exact hn
    · apply no_ascent (P := P) (fun w => 3 * w.count A + 7 * w.count B) 7 ?_ rfl
      · intro w hw
        have ha1 := sa w
        have hb1 := sb w
        have := List.length_pos_iff.mpr hw
        have := decompose ne c w
        have hcost : 15 ≤ 3 * (P B).count A + 7 * (P B).count B := by omega
        have hinc := Nat.mul_le_mul_left (w.count B) hcost
        rw [Nat.mul_add,Nat.mul_left_comm _ 3,Nat.mul_left_comm _ 7] at hinc
        omega
      · intro w; have := decompose ne c w; omega

end ClockSpectra.Binary
