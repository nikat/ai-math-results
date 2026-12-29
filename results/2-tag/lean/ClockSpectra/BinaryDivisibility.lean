import ClockSpectra.BinarySwap

/-! An identity-length congruence for the exceptional binary orientation.

Assume A → A and B → v, with exactly two copies of B in v. A shortest
proof works for every placement of those copies. Every identity has length
divisible by |v|−1. A pulse would give two identity sections with stripe
lengths differing by one. This also works when B itself is bounded and both
copies of B are in one stripe. -/
namespace ClockSpectra.Binary
variable {α : Type} [DecidableEq α] {P : Table α} {A B : α}

theorem copy_formula (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B)
    (ha : P A = [A]) {q : Nat} (hlen : (P B).length = q+1)
    (x : Bool) (w : List α) :
    (sweep P x w).length = (stripe x w).length + (stripe x w).count B * q ∧
    (sweep P x w).count B = (stripe x w).count B * (P B).count B := by
  rw [sweep_stripe]
  generalize stripe x w = u
  constructor
  · rw [length_inc ne c,ha,List.length_cons,List.length_nil,hlen,Nat.mul_succ (u.count B) q,decompose ne c u]
    omega
  · have h := clock_count ne c P u B
    rw [split_stat P (fun v => v.count B) (fun _ _ => List.count_append)] at h
    simpa [ha,List.count_cons_of_ne ne] using h

theorem identity_divisible (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B)
    (ha : P A = [A]) {q : Nat} (hlen : (P B).length = q+1)
    (hb : (P B).count B = 2) {w : List α} (hw : Realizes P w zero) :
    q ∣ w.length := by
  let dist (u : List α) := u.length - u.count B * q + (u.count B * q - u.length)
  suffices ∀ k t, w.count B = k → dist w = t → q ∣ w.length from this _ _ rfl rfl
  intro k
  induction k using Nat.strongRecOn generalizing w with
  | ind k outer =>
    intro t
    induction t using Nat.strongRecOn generalizing w with
    | ind t inner =>
      intro he hdist
      have hp : parity w = false := hw.2 []
      simp [parity] at hp
      have hj := count_stripe B w
      obtain ⟨x,hx⟩ : ∃ x, 2 * (stripe x w).count B ≤ k := by
        by_cases hc : 2 * (stripe false w).count B ≤ k
        · exact ⟨false,hc⟩
        · exact ⟨true,by omega⟩
      have hs : w.length = 2 * (stripe x w).length := by
        obtain ⟨e,f⟩ := stripe_lengths w
        cases x <;> omega
      obtain ⟨hl,hc⟩ := copy_formula ne c ha hlen x w
      rw [hb,Nat.mul_comm] at hc
      have pull (hd : q ∣ (sweep P x w).length) : q ∣ w.length := by
        rw [hl] at hd
        have hv : q ∣ (stripe x w).count B * q := Nat.dvd_mul_left _ _
        rw [hs]
        exact Nat.dvd_mul_left_of_dvd ((Nat.dvd_add_left hv).mp hd) 2
      rcases Nat.lt_or_eq_of_le hx with hlt|heq
      · exact pull (outer _ hlt (realizes_step hw x) _ hc rfl)
      by_cases he' : w.length = k * q
      · rw [he']; exact Nat.dvd_mul_left _ _
      apply pull
      have lt : dist (sweep P x w) < t := by
        have eq : k * q = 2*((stripe x w).count B * q) := by rw [← heq,Nat.mul_assoc]
        unfold dist at hdist ⊢
        rw [he] at hdist
        rw [hc,heq]
        omega
      exact inner _ lt (realizes_step hw x) (hc.trans heq) rfl

theorem copy_class (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B)
    (ha : P A = [A]) (hb : parity (P B) = false) (hn : P B ≠ []) (hp : P B ≠ [B,B]) :
    HasClass P .I := by
  by_cases hh : spectrum P pulse
  case neg => exact classI hh
  obtain ⟨_,hb',_,hb''⟩ := pulse_counts ne c (by simp [ha]) hb hh
  rcases (show (P B).count B = 0 ∨ (P B).count B = 2 by omega) with h0|h2
  · apply no_descent (P := P) (fun i => ?_)
      (fun w => w.count A + (w.count B) * (P B).length)
    · intro w hw
      have hA := clock_count ne c P w A
      have hB := clock_count ne c P w B
      have h₁ := decompose ne c (P B)
      have hle : (P B).length = (P B).count A := by omega
      rw [← hle] at hA
      simp [ha,h0,List.count_cons_of_ne ne] at hB
      simp [ha] at hA
      have hl : 0 < w.count A + w.count B * (P B).length := by
        have := decompose ne c w
        have := List.length_pos_iff.mpr hw
        by_cases h' : w.count B = 0
        · omega
        · exact Nat.add_pos_right _ (Nat.mul_pos (by omega) (List.length_pos_iff.mpr hn))
      rw [show (sweep P false w).count B = 0 by omega,show (sweep P true w).count B = 0 by omega,
        Nat.zero_mul]
      omega
    · rcases c i with rfl|rfl
      · simp [ha]
      · exact hn
  · obtain ⟨w,hw⟩ := hh
    have hh' : parity w = true := hw.2 []
    simp [parity] at hh'
    have hl := List.count_le_length (a := B) (l := P B)
    obtain ⟨q,hq,hq'⟩ : ∃ q, (P B).length = q+1 ∧ 2 ≤ q := by
      have hne : (P B).length ≠ 2 := by
        intro he
        exact hp (pair_of_sole _ he (fun i hi =>
          ((List.count_eq_length.mp (h2.trans he.symm)) i hi).symm))
      exact ⟨(P B).length - 1, by omega, by omega⟩
    have div (x) : q ∣ (stripe x w).length := by
      have hd := identity_divisible ne c ha hq h2 (w := sweep P x w) (realizes_step hw x)
      rw [(copy_formula ne c ha hq x w).1] at hd
      exact (Nat.dvd_add_left (Nat.dvd_mul_left q _)).mp hd
    have hd := div false
    obtain ⟨hu,hv⟩ := stripe_lengths w
    rw [show (stripe false w).length = (stripe true w).length + 1 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right (div true)).mp hd)
    omega

end ClockSpectra.Binary
