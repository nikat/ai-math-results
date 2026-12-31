import ClockSpectra.Characters

/-! Third-bit reduction for nonzero shear on production words. -/
namespace ClockSpectra
variable {α : Type} {P : Table α}

def Recurs (P : Table α) (r s : Bool) : Prop :=
  ∀ m, spectrum P m → ∀ n, m (n+3) = ((r && m (n+1)) ^^ (s && m (n+2)))

def Diagonal (P : Table α) : Prop :=
  ∀ x w y, shear P (sweep P y (sweep P x w)) = shear P (sweep P x w)

def Spanned (P : Table α) : Prop :=
  ∀ χ, TokenCharacter P χ → ∃ r s : Bool, ∀ x w,
    χ (sweep P x w) = ((r && parity (sweep P x w)) ^^ (s && shear P (sweep P x w)))

theorem spanned_of_shear (i j k : α) (cover : ∀ l, l = i ∨ l = j ∨ l = k)
    (hf : FullProjection P) (hs : ∃ l, shear P (P l) = true) : Spanned P := by
  obtain ⟨m,hm,h₁,_⟩ := hf true false
  have hp := spectrum_shift hm
  obtain ⟨w,hw⟩ := hm
  have ha : parity (sweep P false w) = true := (hw.2 [false]).trans h₁
  have hd : ∃ l, parity (P l) ≠ shear P (P l) := by
    apply Classical.byContradiction
    intro hn
    have he : ∀ l, parity (P l) = shear P (P l) :=
      fun l => Classical.byContradiction fun ne => hn ⟨l,ne⟩
    have eq := (parity_character P).ext_sweep (shear_character P) he false w
    rw [shear_translates (realizes_step hw false).2,ha] at eq
    contradiction
  intro χ hχ
  exact rank_three i j k cover hp h₁ (parity_character P) (shear_character P)
    ((parity_character P).nonzero_gen ha) hs hd hχ

theorem Spanned.multiple (span : Spanned P) (hf : FullProjection P)
    {χ : List α → Bool} (hχ : TokenCharacter P χ)
    (hv : ∀ {u m}, Translates P u m → χ u = false) :
    ∃ s : Bool, ∀ x w, χ (sweep P x w) = (s && shear P (sweep P x w)) := by
  obtain ⟨r,s,he⟩ := span _ hχ
  obtain ⟨m,⟨w,hw⟩,ht,_⟩ := hf true false
  have eq := he false w
  have hp : parity (sweep P false w) = true := (hw.2 [false]).trans ht
  have hh := (realizes_step hw false).2
  rw [hv hh, shear_translates hh,hp] at eq
  have hr : r = false := by simpa using eq.symm
  exact ⟨s,by simp [he,hr]⟩

theorem shear_transfer_zero (span : Spanned P) (hf : FullProjection P) :
    ∀ x w, transfer P (shear P) (sweep P x w) = false := by
  have b := shear_character P
  obtain ⟨s,hs⟩ := span.multiple hf b.transfer_char b.transfer_translates
  cases s
  · exact hs
  · have hc := b.add (parity_character P)
    have hz : ∀ x w, transfer P (fun v => shear P v ^^ parity v) (sweep P x w) = false := by
      intro x w
      have he : transfer P (shear P) (sweep P x w) = shear P (sweep P x w) := by
        simpa using hs x w
      unfold transfer at he ⊢
      exact (by decide : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) →
        ((a ^^ c) ^^ (b ^^ d)) = false) _ _ _ _ he
    obtain ⟨r,t,he⟩ := span _ (hc.of_section hz)
    obtain ⟨m,⟨w,hw⟩,h₁,h₂⟩ := hf false true
    have eq := he false w
    have hp : parity (sweep P false w) = false := (hw.2 [false]).trans h₁
    have hq : parity (sweep P false (sweep P false w)) = true :=
      (hw.2 [false,false]).trans h₂
    have hw' := realizes_step hw false
    simp [hp,hq,shear_translates hw'.2,shear_translates (realizes_step hw' false).2] at eq


def NoChildShear (P : Table α) : Prop :=
  ∀ x w y, shear P (sweep P y (sweep P x w)) = false

theorem shear_cases (span : Spanned P) (hf : FullProjection P) :
    NoChildShear P ∨ Diagonal P := by
  have z := shear_transfer_zero span hf
  have hc := (shear_character P).of_section z
  obtain ⟨s,hs⟩ := span.multiple hf hc
    (fun {_ m} h => shear_translates (m := shift m) (fun xs => h (false :: xs)))
  have all (x w y) : shear P (sweep P y (sweep P x w)) =
      (s && shear P (sweep P x w)) := by
    rw [← hs]
    cases y
    · rfl
    · exact (by decide : ∀ a b : Bool, (a ^^ b) = false → b = a) _ _ (z x w)
  cases s
  · exact Or.inl all
  · exact Or.inr (by intro x w y; simpa using all x w y)

theorem Primitive.second_mul (P : Table α) (u v : List α) :
    second P (u ++ v) =
      (second P u ^^ second P v ^^ (parity u && shear P v)) := by
  unfold second shear
  rw [sweep_append, parity_append, Bool.false_xor]
  cases parity u
  · simp
  · exact (by decide : ∀ a b c : Bool, (a ^^ c) = (a ^^ b ^^ (true && (b ^^ c)))) _ _ _

private theorem second_right {v : List α} (hv : shear P v = false) (u : List α) :
    second P (u ++ v) = (second P u ^^ second P v) := by
  simp [Primitive.second_mul,hv]

theorem third_char (h : NoChildShear P) : TokenCharacter P (transfer P (second P)) where
  empty := rfl
  step i x w := by
    unfold transfer
    rw [sweep_append,sweep_append,second_right (h x w _),second_right (h x w _)]
    cases parity (P i) <;> simp only [Bool.true_xor,Bool.false_xor,Bool.not_false,Bool.not_true]
    · exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
        ((a ^^ c) ^^ (b ^^ d))) _ _ _ _
    · exact (by decide : ∀ a b c d : Bool, ((a ^^ d) ^^ (c ^^ b)) =
        ((a ^^ c) ^^ (b ^^ d))) _ _ _ _
  agrees {u v m} hu hv := by
    have he (z) (hz : Translates P z m) (x) : second P (sweep P x z) = m 2 := hz [x,false]
    simp [transfer, he _ hu, he _ hv]

def adjusted (P : Table α) (s : Bool) (u : List α) : Bool :=
  second P (sweep P false u) ^^ (s && second P u)

theorem adjusted_char (h : NoChildShear P) (s : Bool)
    (hs : ∀ x w, transfer P (second P) (sweep P x w) = (s && shear P (sweep P x w))) :
    TokenCharacter P (adjusted P s) where
  empty := by simp [adjusted,second,parity,sweep]
  step i x w := by
    unfold adjusted
    rw [sweep_append,second_right (h x w _)]
    unfold second
    rw [sweep_append,parity_append,Bool.false_xor]
    have eq := hs x w
    unfold transfer shear second at eq
    cases parity (P i)
    · exact (by decide : ∀ a b c d t : Bool, ((a ^^ b) ^^ (t && (c ^^ d))) =
        ((a ^^ (t && c)) ^^ (b ^^ (t && d)))) _ _ _ _ _
    · exact (by decide : ∀ a b c d e f t : Bool, (b ^^ e) = (t && (d ^^ f)) →
        ((a ^^ e) ^^ (t && (c ^^ f))) = ((a ^^ (t && c)) ^^ (b ^^ (t && d)))) _ _ _ _ _ _ _ eq
  agrees {u v m} hu hv := by
    have he (z) (hz : Translates P z m) : adjusted P s z = (m 2 ^^ (s && m 1)) := by
      unfold adjusted
      rw [show second P (sweep P false z) = m 2 from hz [false,false],
        show second P z = m 1 from hz [false]]
    exact (he _ hu).trans (he _ hv).symm

/-- One set of coefficients gives both the recurrence on translations
    and the local law on every generator. -/
theorem shear_coefficients (span : Spanned P) (hf : FullProjection P) (h : NoChildShear P) :
    ∃ r s t : Bool, Recurs P r s ∧ ∀ i x, second P (sweep P x (P i)) =
      ((s && parity (sweep P x (P i))) ^^ (r && parity (P i)) ^^ (t && shear P (P i))) := by
  obtain ⟨s,hs⟩ := span.multiple hf (third_char h) (by
    intro w m hw
    have he (x) : second P (sweep P x w) = m 2 := hw [x,false]
    simp [transfer,he])
  obtain ⟨r,t,he⟩ := span _ (adjusted_char h s hs)
  have law (v : List α)
      (u : transfer P (second P) v = (s && shear P v))
      (e : adjusted P s v = ((r && parity v) ^^ (t && shear P v))) (x : Bool) :
      second P (sweep P x v) =
        ((s && parity (sweep P x v)) ^^ (r && parity v) ^^ (t && shear P v)) := by
    unfold transfer shear at u
    unfold adjusted at e
    have l : second P (sweep P false v) =
        ((s && second P v) ^^ (r && parity v) ^^ (t && shear P v)) := by
      exact (by decide : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → a = (b ^^ c ^^ d))
        _ _ _ _ e
    cases x
    · exact l
    · rw [Bool.and_xor_distrib_left,l] at u
      exact (by decide : ∀ a b c d j : Bool, (a ^^ b ^^ c ^^ j) = (a ^^ d) →
        j = (d ^^ b ^^ c)) _ _ _ _ _ u
  refine ⟨r,s,t,?_,fun i x => law _ (by simpa [sweep] using hs false [i])
    (by simpa [sweep] using he false [i]) x⟩
  intro m hm n
  obtain ⟨w,hw⟩ := spectrum_drop hm n
  have h₁ : parity (sweep P false w) = m (n+1) := hw.2 [false]
  have h₂ : parity (sweep P false (sweep P false w)) = m (n+2) := hw.2 [false,false]
  have h₃ : second P (sweep P false (sweep P false w)) = m (n+3) := hw.2 [false,false,false]
  simpa [h₁,h₂,h₃,shear_translates (realizes_step hw false).2,Bool.xor_comm]
    using law _ (hs false w) (he false w) false

theorem shear_recurrence (span : Spanned P) (hf : FullProjection P) (h : NoChildShear P) :
    ∃ r s, Recurs P r s := by
  obtain ⟨r,s,_,hr,_⟩ := shear_coefficients span hf h
  exact ⟨r,s,hr⟩

end ClockSpectra
