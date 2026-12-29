import ClockSpectra.Model

/-!
# Interleaving and exact lengths

A physical word supplies two index words by taking its stripes. Each
index costs one, including any index with empty production. This distinction
is essential when comparing the lengths of the two stripes.
-/

namespace ClockSpectra
variable {α : Type} {P : Table α} {m : Mask} {n j : Nat}

/-- A bounded clock with exactly this many physical letters. -/
def ProgramLength (P : Table α) (m : Mask) (n : Nat) : Prop :=
  ∃ w, w.length = n ∧ Realizes P w m

/-- Membership of the token length in Λ(m). Only the expanded block
    has to act as a bounded translation. -/
def TokenLength (P : Table α) (m : Mask) (n : Nat) : Prop :=
  ∃ is : List α, is.length = n ∧ Realizes P (is.flatMap P) m

/-- A minimum with an attainment requirement, hence false for an empty set. -/
def Minimum (S : Nat → Prop) (n : Nat) : Prop := S n ∧ ∀ k, S k → n ≤ k

theorem spectrum_iff_length (P : Table α) (m : Mask) :
    spectrum P m ↔ ∃ n, ProgramLength P m n := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w.length,w,rfl,hw⟩
  · rintro ⟨_,w,_,hw⟩
    exact ⟨w,hw⟩

theorem stripe_lengths (w : List α) :
    (stripe true w).length = w.length / 2 ∧
    (stripe false w).length = (w.length + 1) / 2 := by
  induction w with
  | nil => simp [stripe]
  | cons i w ih =>
    change (stripe false w).length = (w.length + 1) / 2 ∧
      (stripe true w).length + 1 = (w.length + 1 + 1) / 2
    omega

private theorem interleave_stripes (a : Bool) (u v : List α)
    (h : u.length = v.length + a.toNat) :
    ∃ w, stripe false w = u ∧ stripe true w = v ∧ w.length = 2 * v.length + a.toNat := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => exact ⟨[],rfl,rfl,h⟩
    | cons i u =>
      have hu : u.length = 0 := by
        simp only [List.length_nil,List.length_cons] at h
        have ha : a.toNat ≤ 1 := by cases a <;> decide
        omega
      have := List.length_eq_zero_iff.mp hu
      subst u
      exact ⟨[i],rfl,rfl,h⟩
  | cons i v ih =>
    cases u with
    | nil => simp at h; omega
    | cons k u =>
      simp only [List.length_cons] at h
      obtain ⟨w,h₀,h₁,hw⟩ := ih u (by omega)
      refine ⟨k :: i :: w, ?_, ?_, ?_⟩
      · exact congrArg (List.cons k) h₀
      · exact congrArg (List.cons i) h₁
      · simp only [List.length_cons]; omega

/-- Exact interleaving for arbitrary productions, even if no eraser exists. -/
theorem interleaving (P : Table α) (a : Bool) (m : Mask) (n : Nat) :
    ProgramLength P (prepend a m) n ↔
      ∃ j, n = 2*j + a.toNat ∧ TokenLength P m j ∧ TokenLength P m (j+a.toNat) := by
  constructor
  · rintro ⟨w,rfl,h⟩
    have hp : parity w = a := (realizes_iff.mp h).1
    have hl : w.length = 2 * (w.length / 2) + a.toNat := by
      cases a <;> simp [parity] at hp ⊢ <;> omega
    have h₀ := realizes_step h false
    have h₁ := realizes_step h true
    rw [sweep_stripe] at h₀ h₁
    obtain ⟨hodd,heven⟩ := stripe_lengths w
    refine ⟨_,hl,⟨_,hodd,h₁⟩,⟨_,?_,h₀⟩⟩
    cases a <;> simp at hl ⊢ <;> omega
  · rintro ⟨j,rfl,⟨v,hv,gv⟩,⟨u,hu,gu⟩⟩
    obtain ⟨w,h₀,h₁,hw⟩ := interleave_stripes a u v (by omega)
    refine ⟨w,by omega,realizes_iff.mpr ⟨?_,?_⟩⟩
    · cases a <;> simp [prepend,parity,hw] <;> omega
    · intro x
      rw [sweep_stripe]
      cases x
      · rw [h₀]; exact gu
      · rw [h₁]; exact gv

/-- The shift image of the spectrum is precisely the mask set of
    bounded production products. -/
theorem suffix_member_iff (P : Table α) (m : Mask) :
    (∃ k, spectrum P k ∧ shift k = m) ↔ ∃ j, TokenLength P m j := by
  constructor
  · rintro ⟨k,⟨w,hw⟩,rfl⟩
    have h := realizes_step hw true
    rw [sweep_stripe] at h
    exact ⟨_,_,rfl,h⟩
  · rintro ⟨j,h⟩
    refine ⟨prepend false m, (spectrum_iff_length ..).mpr ⟨2*j,?_⟩,rfl⟩
    exact (interleaving ..).mpr ⟨j,rfl,h,h⟩

theorem token_pad {e : α} (he : P e = []) (h : TokenLength P m n) :
    TokenLength P m (n+1) := by
  obtain ⟨u,rfl,hu⟩ := h
  exact ⟨e :: u,rfl,by simpa [he] using hu⟩

theorem length_with_eraser {e : α} (he : P e = []) (a : Bool) (m : Mask) (n : Nat) :
    ProgramLength P (prepend a m) n ↔ ∃ j, n = 2*j + a.toNat ∧ TokenLength P m j := by
  rw [interleaving]
  constructor
  · rintro ⟨j,rfl,h,_⟩
    exact ⟨j,rfl,h⟩
  · rintro ⟨j,rfl,h⟩
    refine ⟨j,rfl,h,?_⟩
    cases a
    · exact h
    · exact token_pad he h

/-- Exact length formula in both directions, including attainment. -/
theorem minimum_with_eraser {e : α} (he : P e = []) (a : Bool) (m : Mask) (n : Nat) :
    Minimum (ProgramLength P (prepend a m)) n ↔
      ∃ d, n = 2*d + a.toNat ∧ Minimum (TokenLength P m) d := by
  constructor
  · rintro ⟨hn,hmin⟩
    obtain ⟨d,rfl,hd⟩ := (length_with_eraser he a m n).mp hn
    refine ⟨d,rfl,hd,?_⟩
    intro k hk
    have := hmin _ ((length_with_eraser he a m _).mpr ⟨k,rfl,hk⟩)
    omega
  · rintro ⟨d,rfl,hd,hmin⟩
    refine ⟨(length_with_eraser he a m _).mpr ⟨d,rfl,hd⟩,?_⟩
    intro k hk
    obtain ⟨j,rfl,hj⟩ := (length_with_eraser he a m k).mp hk
    specialize hmin _ hj
    omega

/-! The identity length set is an additive monoid. Its least positive
difference, when there is one, computes its gcd. This proof works for
unbounded sets without selecting a finite list of generators. -/

theorem identity_length_zero (P : Table α) : TokenLength P zero 0 :=
  ⟨[],rfl,realizes_nil P⟩

theorem identity_length_add (h : TokenLength P zero n) (g : TokenLength P zero j) :
    TokenLength P zero (n+j) := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := g
  refine ⟨u ++ v,List.length_append,?_⟩
  rw [List.flatMap_append]
  exact realizes_add hu hv

/-- The greatest common divisor in the divisibility order.
    The gcd of the singleton containing zero is zero. -/
def LengthGcd (S : Nat → Prop) (d : Nat) : Prop :=
  (∀ n, S n → d ∣ n) ∧ ∀ k, (∀ n, S n → k ∣ n) → k ∣ d

theorem minimum_exists {S : Nat → Prop} (h : ∃ n, S n) : ∃ n, Minimum S n := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ j, j < n ∧ S j
    · obtain ⟨j,hj,gj⟩ := h
      exact ih j hj gj
    · refine ⟨n,hn,?_⟩
      intro j hj
      exact Nat.le_of_not_gt (fun lt => h ⟨j,lt,hj⟩)

private def gap (S : Nat → Prop) (d : Nat) := ∃ n, S n ∧ S (n+d)

private theorem least_gap_dvd {S : Nat → Prop} {d : Nat}
    (hadd : ∀ {i j}, S i → S j → S (i+j))
    (hd : Minimum (fun t => 0 < t ∧ gap S t) d) (n : Nat) (hn : gap S n) : d ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · rw [h]; exact Nat.dvd_zero _
    have hdn := hd.2 n ⟨Nat.pos_of_ne_zero h,hn⟩
    have hdpos := hd.1.1
    have hsub : gap S (n-d) := by
      obtain ⟨x,hx,hxn⟩ := hn
      obtain ⟨y,hy,hyd⟩ := hd.1.2
      refine ⟨x+(y+d),hadd hx hyd,?_⟩
      rw [show x + (y+d) + (n-d) = x+n+y by omega]
      exact hadd hxn hy
    have hdiv := ih (n-d) (by omega) hsub
    simpa only [Nat.sub_add_cancel hdn] using Nat.dvd_add hdiv (Nat.dvd_refl d)

private theorem gap_one_iff_gcd {S : Nat → Prop} (hzero : S 0)
    (hadd : ∀ {i j}, S i → S j → S (i+j)) : gap S 1 ↔ LengthGcd S 1 := by
  constructor
  · rintro ⟨n,hn,hn'⟩
    refine ⟨fun i _ => Nat.one_dvd i, ?_⟩
    intro k hk
    have h := Nat.dvd_sub (hk _ hn') (hk _ hn)
    simpa using h
  · intro hg
    have hex : ∃ n, 0 < n ∧ gap S n := by
      apply Classical.byContradiction
      intro hn
      have hdiv : ∀ n, S n → 0 ∣ n := by
        intro n h
        by_cases hz : n = 0
        · rw [hz]; exact Nat.dvd_zero _
        · exact False.elim (hn ⟨n, Nat.pos_of_ne_zero hz, 0, hzero, by simpa using h⟩)
      have := Nat.eq_one_of_dvd_one (hg.2 0 hdiv)
      contradiction
    obtain ⟨d, hd⟩ := minimum_exists hex
    have hdiv : ∀ n, S n → d ∣ n := fun n h =>
      least_gap_dvd hadd hd n ⟨0,hzero,by simpa using h⟩
    have heq : d = 1 := Nat.eq_one_of_dvd_one (hg.2 _ hdiv)
    exact heq ▸ hd.1.2

theorem pulse_iff_consecutive (P : Table α) :
    spectrum P pulse ↔ ∃ j, TokenLength P zero j ∧ TokenLength P zero (j+1) := by
  rw [spectrum_iff_length]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨j,_,hj,hj'⟩ := (interleaving P true zero n).mp h
    exact ⟨j,hj,hj'⟩
  · rintro ⟨j,hj,hj'⟩
    exact ⟨2*j+1, (interleaving P true zero _).mpr ⟨j,rfl,hj,hj'⟩⟩

/-- The gcd-one test for a nontrivial bounded spectrum. -/
theorem nonzero_iff_gcd_one (P : Table α) :
    (∃ m, spectrum P m ∧ m ≠ zero) ↔ LengthGcd (TokenLength P zero) 1 := by
  rw [← gap_one_iff_gcd (identity_length_zero P) identity_length_add]
  change _ ↔ ∃ j, TokenLength P zero j ∧ TokenLength P zero (j+1)
  rw [← pulse_iff_consecutive]
  constructor
  · rintro ⟨m,hm,hne⟩
    exact spectrum_pulse hm hne
  · intro hp
    exact ⟨pulse,hp,fun h => Bool.noConfusion (congrFun h 0)⟩

end ClockSpectra

