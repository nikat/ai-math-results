import ClockSpectra.Model

/-!
# The missing character and the two-letter upper bound

A binary character only needs to be additive when a production is prefixed to a
section. This formulation works directly on physical words and avoids constructing
a group of actions. The transfer of a character is its XOR over both sections.

The first two upper bounds are unconditional. On three letters we prove the rank
bound and settle the zero-shear branch. Its period-three exclusion uses a maximal
count of active production factors in place of a stationary distribution.
-/
namespace ClockSpectra
variable {α : Type} {P : Table α} {m : Mask}

/-- A statistic on words that is additive on production products and takes
the same value on any two realizations of a given translation. -/
structure TokenCharacter (P : Table α) (χ : List α → Bool) : Prop where
  empty : χ [] = false
  step : ∀ (i : α) (x : Bool) (w : List α),
    χ (P i ++ sweep P x w) = (χ (P i) ^^ χ (sweep P x w))
  agrees : ∀ {u v : List α} {m : Mask},
    Translates P u m → Translates P v m → χ u = χ v

section
variable {χ ψ : List α → Bool}

theorem TokenCharacter.add (h : TokenCharacter P χ) (k : TokenCharacter P ψ) :
    TokenCharacter P (fun w => χ w ^^ ψ w) where
  empty := by simp [h.empty, k.empty]
  step i x w := by
    rw [h.step, k.step]
    exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
      ((a ^^ c) ^^ (b ^^ d))) _ _ _ _
  agrees h₁ h₂ := by rw [h.agrees h₁ h₂, k.agrees h₁ h₂]

/-- A character is determined on every section by its values on productions. -/
theorem TokenCharacter.ext_sweep (h : TokenCharacter P χ) (k : TokenCharacter P ψ)
    (hgen : ∀ i, χ (P i) = ψ (P i)) (x : Bool) (w : List α) :
    χ (sweep P x w) = ψ (sweep P x w) := by
  induction w generalizing x with
  | nil => simp [sweep, h.empty, k.empty]
  | cons i w ih =>
    cases x
    · simp only [sweep, Bool.false_eq_true, ite_false]
      rw [h.step, k.step, hgen, ih]
    · exact ih false

theorem zero_character (P : Table α) : TokenCharacter P (fun _ => false) where
  empty := rfl
  step _ _ _ := rfl
  agrees _ _ := rfl

/-- All-one values on the generators would transfer to the root flip. -/
theorem TokenCharacter.transfer_ones (h : TokenCharacter P χ)
    (hgen : ∀ i, χ (P i) = true) (w : List α) :
    (χ (sweep P false w) ^^ χ (sweep P true w)) = parity w := by
  induction w with
  | nil => simp [sweep, parity]
  | cons i w ih =>
    simp only [sweep, Bool.false_eq_true, ite_false, ite_true]
    rw [h.step, hgen, parity_cons, ← ih]
    exact (by decide : ∀ a b : Bool, ((true ^^ b) ^^ a) = !(a ^^ b)) _ _

/-- A translation with nonzero first bit precludes the all-ones character. -/
theorem missing_character (h : TokenCharacter P χ)
    (hm : spectrum P m) (hm₀ : m 0 = true) : ¬ ∀ i, χ (P i) = true := by
  rintro hall
  obtain ⟨w, _, hw⟩ := hm
  have hs (x : Bool) : Translates P (sweep P x w) (shift m) := fun xs => hw (x :: xs)
  have ht := h.transfer_ones hall w
  have hr : parity w = true := (hw []).trans hm₀
  rw [h.agrees (hs false) (hs true), Bool.xor_self, hr] at ht
  contradiction

end

theorem parity_character (P : Table α) : TokenCharacter P parity where
  empty := rfl
  step _ _ _ := parity_append _ _
  agrees h k := (h []).trans (k []).symm

/-- Coefficient of the first input bit in the second flip. -/
def shear (P : Table α) (w : List α) :=
  parity (sweep P false w) ^^ parity (sweep P true w)

theorem shear_append (P : Table α) (u v : List α) :
    shear P (u ++ v) = (shear P u ^^ shear P v) := by
  simp only [shear, sweep_append, parity_append]
  cases parity u <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false]
  · exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
      ((a ^^ c) ^^ (b ^^ d))) _ _ _ _
  · exact (by decide : ∀ a b c d : Bool, ((a ^^ d) ^^ (c ^^ b)) =
      ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

theorem shear_translates {w : List α} (h : Translates P w m) :
    shear P w = false := by
  have hs (x : Bool) : parity (sweep P x w) = m 1 := h [x]
  simp [shear, hs]

theorem shear_character (P : Table α) : TokenCharacter P (shear P) where
  empty := rfl
  step _ _ _ := shear_append P _ _
  agrees h k := (shear_translates h).trans (shear_translates k).symm

/-- Constant term in the second flip. -/
def second (P : Table α) (w : List α) := parity (sweep P false w)

theorem second_character (h : ∀ x w, shear P (sweep P x w) = false) :
    TokenCharacter P (second P) where
  empty := rfl
  step i x w := by
    unfold second
    rw [sweep_append, parity_append, Bool.false_xor]
    cases parity (P i)
    · rfl
    · have hu := h x w
      unfold shear at hu
      rw [show parity (sweep P true (sweep P x w)) = parity (sweep P false (sweep P x w)) from
        (by decide : ∀ a b : Bool, (a ^^ b) = false → b = a) _ _ hu]
  agrees h k := (h [false]).trans (k [false]).symm

private theorem section_character_zero {χ : List α → Bool} (h : TokenCharacter P χ)
    (hgen : ∀ i, χ (P i) = false) (x : Bool) (w : List α) :
    χ (sweep P x w) = false := h.ext_sweep (zero_character P) hgen x w

/-- On one letter the suffix vanishes. -/
theorem upper_one (P : Table α) (i : α) (cover : ∀ k, k = i) :
    ∀ m, spectrum P m → space .II m := by
  intro m h n
  apply Bool.eq_false_iff.mpr
  intro hn
  have ht := spectrum_drop h n
  have hall : ∀ j, parity (P j) = false := by
    intro j
    apply Bool.eq_false_iff.mpr
    intro hj
    exact missing_character (parity_character P) (spectrum_shift ht) hn
      (fun l => by rw [cover l, ← cover j, hj])
  obtain ⟨w, _, hw⟩ := ht
  have hf : m (n+1) = false :=
    (hw [false]).symm.trans (section_character_zero (parity_character P) hall false w)
  exact Bool.false_ne_true (hf.symm.trans hn)

private theorem factor_bits :
    ∀ a b x y : Bool,
      ¬(a = true ∧ b = true) →
      ¬(a = false ∧ b = false) →
      ¬(x = true ∧ y = true) →
      ¬((x ^^ a) = true ∧ (y ^^ b) = true) →
      x = ((x ^^ y) && a) ∧ y = ((x ^^ y) && b) := by decide

theorem TokenCharacter.scale {χ : List α → Bool} (h : TokenCharacter P χ) (c : Bool) :
    TokenCharacter P (fun w => c && χ w) := by
  cases c
  · exact zero_character P
  · simpa using h

/-- On at most two letters, if a nonzero first suffix bit occurs, every
character is a multiple of parity on production products. -/
theorem factor_two (i j : α) (cover : ∀ k, k = i ∨ k = j)
    (hm : spectrum P m) (hm₁ : m 1 = true)
    {χ : List α → Bool} (hχ : TokenCharacter P χ) :
    ∃ c : Bool, ∀ x w, χ (sweep P x w) = (c && parity (sweep P x w)) := by
  have no_ones {ψ : List α → Bool} (hψ : TokenCharacter P ψ) :
      ¬(ψ (P i) = true ∧ ψ (P j) = true) := by
    rintro ⟨hi,hj⟩
    apply missing_character hψ (spectrum_shift hm) hm₁
    intro l
    rcases cover l with rfl|rfl
    · exact hi
    · exact hj
  have ha := parity_character P
  have nz : ¬(parity (P i) = false ∧ parity (P j) = false) := by
    rintro ⟨hi,hj⟩
    have hall (l) : parity (P l) = false := by
      rcases cover l with rfl|rfl
      · exact hi
      · exact hj
    obtain ⟨w, _, hw⟩ := hm
    have hzero := section_character_zero ha hall false w
    exact Bool.false_ne_true (hzero.symm.trans ((hw [false]).trans hm₁))
  obtain ⟨hi,hj⟩ := factor_bits _ _ _ _ (no_ones ha) nz (no_ones hχ) (no_ones (hχ.add ha))
  let c := χ (P i) ^^ χ (P j)
  refine ⟨c, hχ.ext_sweep (ha.scale c) ?_⟩
  intro l
  rcases cover l with rfl|rfl
  · exact hi
  · exact hj

/-- A single table-wide choice of the scalar controls the entire suffix space. -/
theorem upper_two (P : Table α) (i j : α) (cover : ∀ k, k = i ∨ k = j) :
    (∀ m, spectrum P m → space .III m) ∨ (∀ m, spectrum P m → space .IV m) := by
  by_cases h : ∃ m, spectrum P m ∧ m 1 = true
  · obtain ⟨m,hm,hm₁⟩ := h
    obtain ⟨b,hb⟩ := factor_two i j cover hm hm₁ (shear_character P)
    have hb₀ : b = false := by
      obtain ⟨w,hw⟩ := hm
      have h₁ : parity (sweep P false w) = true := (hw.2 [false]).trans hm₁
      have h₀ := shear_translates (realizes_step hw false).2
      rw [hb, h₁, Bool.and_true] at h₀
      exact h₀
    have hs : ∀ x w, shear P (sweep P x w) = false := by simp [hb, hb₀]
    obtain ⟨c,hc⟩ := factor_two i j cover hm hm₁ (second_character hs)
    have recu (u : Mask) (hu : spectrum P u) (n : Nat) :
        u (n+2) = (c && u (n+1)) := by
      obtain ⟨w,_,hw⟩ := spectrum_drop hu n
      have h₂ : second P (sweep P false w) = u (n+2) := hw [false,false]
      have h₁ : parity (sweep P false w) = u (n+1) := hw [false]
      rw [← h₂, ← h₁, hc]
    cases c
    · left
      intro u hu n
      exact recu u hu n
    · right
      intro u hu n
      simpa using recu u hu n
  · left
    intro u hu n
    apply Bool.eq_false_iff.mpr
    intro h₁
    exact h ⟨_, spectrum_drop hu (n+1), h₁⟩

section Rank
variable {χ ψ η : List α → Bool}

private theorem xor_swap :
    ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide

private theorem xor_swap_eq :
    ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d) := by decide

private theorem xor_zero_eq :
    ∀ a b : Bool, (a ^^ b) = false → a = b := by decide

private theorem span_bits :
    ∀ a b c d : Bool,
      ¬(a = false ∧ b = false) → ¬(c = false ∧ d = false) → ¬(a = c ∧ b = d) →
      ∀ x y : Bool, ∃ r s : Bool, x = ((r && a) ^^ (s && c)) ∧ y = ((r && b) ^^ (s && d)) := by
  decide

/-- Differences relative to the first production embed the space of characters in
two bits. Any two independent characters therefore span the entire space. -/
theorem rank_three (i j k : α) (cover : ∀ l, l = i ∨ l = j ∨ l = k)
    (hm : spectrum P m) (hm₀ : m 0 = true)
    (hχ : TokenCharacter P χ) (hψ : TokenCharacter P ψ)
    (hnχ : ∃ l, χ (P l) = true) (hnψ : ∃ l, ψ (P l) = true)
    (hd : ∃ l, χ (P l) ≠ ψ (P l)) (hη : TokenCharacter P η) :
    ∃ r s : Bool, ∀ x w, η (sweep P x w) =
      ((r && χ (sweep P x w)) ^^ (s && ψ (sweep P x w))) := by
  have const_zero {φ : List α → Bool} (hφ : TokenCharacter P φ)
      (hj : φ (P i) = φ (P j)) (hk : φ (P i) = φ (P k)) :
      ∀ l, φ (P l) = false := by
    have hc (l) : φ (P l) = φ (P i) := by
      rcases cover l with rfl|rfl|rfl
      · rfl
      · exact hj.symm
      · exact hk.symm
    intro l
    apply Bool.eq_false_iff.mpr
    intro hl
    exact missing_character hφ hm hm₀ (fun t => (hc t).trans ((hc l).symm.trans hl))
  let Δ (φ : List α → Bool) (l : α) := φ (P i) ^^ φ (P l)
  have hn {φ : List α → Bool} (hφ : TokenCharacter P φ) (hp : ∃ l, φ (P l) = true) :
      ¬(Δ φ j = false ∧ Δ φ k = false) := by
    rintro ⟨hj,hk⟩
    obtain ⟨l,hl⟩ := hp
    exact Bool.false_ne_true ((const_zero hφ (xor_zero_eq _ _ hj) (xor_zero_eq _ _ hk) l).symm.trans hl)
  have hdiff : ¬(Δ χ j = Δ ψ j ∧ Δ χ k = Δ ψ k) := by
    rintro ⟨hj,hk⟩
    obtain ⟨l,hl⟩ := hd
    exact hl (xor_zero_eq _ _ (const_zero (hχ.add hψ)
      (xor_swap_eq _ _ _ _ hj) (xor_swap_eq _ _ _ _ hk) l))
  obtain ⟨r,s,hj,hk⟩ :=
    span_bits _ _ _ _ (hn hχ hnχ) (hn hψ hnψ) hdiff (Δ η j) (Δ η k)
  let φ := fun w => (r && χ w) ^^ (s && ψ w)
  have hφ : TokenCharacter P φ := (hχ.scale r).add (hψ.scale s)
  have heq (l : α) (hl : Δ η l = ((r && Δ χ l) ^^ (s && Δ ψ l))) :
      (η (P i) ^^ φ (P i)) = (η (P l) ^^ φ (P l)) := by
    apply xor_swap_eq
    unfold φ
    rw [xor_swap, ← Bool.and_xor_distrib_left, ← Bool.and_xor_distrib_left]
    exact hl
  refine ⟨r, s, hη.ext_sweep hφ ?_⟩
  intro l
  exact xor_zero_eq _ _ (const_zero (hη.add hφ) (heq _ hj) (heq _ hk) l)

theorem TokenCharacter.flatMap_cons (h : TokenCharacter P χ)
    (i : α) (u : List α) :
    χ ((i :: u).flatMap P) = (χ (P i) ^^ χ (u.flatMap P)) := by
  simpa only [List.flatMap_cons, sweep_double] using h.step i false (double u)

theorem TokenCharacter.flatMap_append (h : TokenCharacter P χ) (u v : List α) :
    χ (u.flatMap P ++ v.flatMap P) = (χ (u.flatMap P) ^^ χ (v.flatMap P)) := by
  rw [← List.flatMap_append]
  induction u with
  | nil => simp [h.empty]
  | cons i u ih =>
    rw [List.cons_append, h.flatMap_cons, h.flatMap_cons, ih, Bool.xor_assoc]

theorem TokenCharacter.append_sweep (h : TokenCharacter P χ)
    (x y : Bool) (u v : List α) :
    χ (sweep P x u ++ sweep P y v) = (χ (sweep P x u) ^^ χ (sweep P y v)) := by
  rw [sweep_stripe, sweep_stripe, h.flatMap_append]

def transfer (P : Table α) (χ : List α → Bool) (w : List α) :=
  χ (sweep P false w) ^^ χ (sweep P true w)

theorem TokenCharacter.transfer_translates (h : TokenCharacter P χ)
    {w : List α} (hw : Translates P w m) : transfer P χ w = false := by
  have hs (x : Bool) : Translates P (sweep P x w) (shift m) := fun xs => hw (x :: xs)
  unfold transfer
  rw [h.agrees (hs false) (hs true), Bool.xor_self]

theorem TokenCharacter.transfer_append (h : TokenCharacter P χ) (u v : List α) :
    transfer P χ (u ++ v) = (transfer P χ u ^^ transfer P χ v) := by
  simp only [transfer, sweep_append, h.append_sweep]
  rw [xor_swap]
  cases parity u <;> simp [Bool.xor_comm]

theorem TokenCharacter.transfer_char (h : TokenCharacter P χ) :
    TokenCharacter P (transfer P χ) where
  empty := by simp [transfer, sweep]
  step _ _ _ := h.transfer_append _ _
  agrees f g := (h.transfer_translates f).trans (h.transfer_translates g).symm

theorem TokenCharacter.of_section (h : TokenCharacter P χ)
    (ht : ∀ x w, transfer P χ (sweep P x w) = false) :
    TokenCharacter P (fun w => χ (sweep P false w)) where
  empty := h.empty
  step i x w := by
    rw [sweep_append, h.append_sweep, Bool.false_xor]
    cases parity (P i)
    · rfl
    · rw [xor_zero_eq _ _ (ht x w)]
  agrees {u v m} hu hv :=
    h.agrees (m := shift m) (fun xs => hu (false :: xs)) (fun xs => hv (false :: xs))

end Rank

/-- Every pair occurs as the first two bits of a suffix mask. -/
def FullProjection (P : Table α) : Prop :=
  ∀ a b : Bool, ∃ m, spectrum P m ∧ m 1 = a ∧ m 2 = b

private theorem full_of_pairs {m k : Mask}
    (hm : spectrum P m) (hk : spectrum P k)
    (hm₁ : ¬(m 1 = false ∧ m 2 = false)) (hk₁ : ¬(k 1 = false ∧ k 2 = false))
    (hd : ¬(m 1 = k 1 ∧ m 2 = k 2)) : FullProjection P := by
  have scale (c : Bool) {u : Mask} (hu : spectrum P u) :
      spectrum P (fun t => c && u t) := by
    cases c
    · exact spectrum_zero P
    · simpa using hu
  intro a b
  obtain ⟨r,s,ha,hb⟩ := span_bits _ _ _ _ hm₁ hk₁ hd a b
  exact ⟨_, spectrum_add (scale r hm) (scale s hk), ha.symm, hb.symm⟩

/-- If the first two suffix bits fail to span, either all second suffix bits
vanish or every pair is diagonal. Shift invariance promotes this to all times. -/
theorem projection_or_low (P : Table α) :
    FullProjection P ∨ (∀ m, spectrum P m → space .III m) ∨
      (∀ m, spectrum P m → space .IV m) := by
  by_cases h : ∃ m, spectrum P m ∧ m 2 = true
  · obtain ⟨m,hm,h₂⟩ := h
    cases h₁ : m 1 with
    | false =>
      left
      apply full_of_pairs hm (spectrum_shift hm)
      · simp [h₂]
      · simp [shift, h₂]
      · simp [shift, h₁, h₂]
    | true =>
      by_cases g : ∃ u, spectrum P u ∧ u 2 ≠ u 1
      · obtain ⟨u,hu,hd⟩ := g
        left
        apply full_of_pairs hm hu
        · simp [h₁]
        · rintro ⟨ha,hb⟩
          exact hd (hb.trans ha.symm)
        · rintro ⟨ha,hb⟩
          exact hd (hb.symm.trans (h₂.trans (h₁.symm.trans ha)))
      · right; right
        intro u hu n
        exact Classical.byContradiction fun hd => g ⟨_,spectrum_drop hu n,hd⟩
  · right; left
    intro u hu n
    exact Bool.eq_false_iff.mpr fun ht => h ⟨_,spectrum_drop hu n,ht⟩

theorem TokenCharacter.nonzero_gen {χ : List α → Bool} (h : TokenCharacter P χ)
    {x : Bool} {w : List α} (h₁ : χ (sweep P x w) = true) : ∃ l, χ (P l) = true := by
  apply Classical.byContradiction
  intro hn
  have hall (l : α) : χ (P l) = false := Bool.eq_false_iff.mpr (fun t => hn ⟨l,t⟩)
  exact Bool.false_ne_true ((section_character_zero h hall x w).symm.trans h₁)

section Flat
variable (i j k : α) (cover : ∀ l, l = i ∨ l = j ∨ l = k)
    (hf : FullProjection P) (hb : ∀ x w, shear P (sweep P x w) = false)

include cover hf hb

/-- In the shear-zero branch the first two flips give the dual basis. -/
theorem flat_span {χ : List α → Bool} (hχ : TokenCharacter P χ) :
    ∃ r s : Bool, ∀ x w, χ (sweep P x w) =
      ((r && parity (sweep P x w)) ^^ (s && second P (sweep P x w))) := by
  obtain ⟨m,hm,h₁,h₂⟩ := hf true false
  obtain ⟨u,hu,u₁,u₂⟩ := hf false true
  have hs := spectrum_shift hm
  obtain ⟨w,_,hw⟩ := hm
  obtain ⟨v,_,hv⟩ := hu
  have ha := parity_character P
  have hc := second_character hb
  have ha₁ : parity (sweep P false w) = true := (hw [false]).trans h₁
  have hc₁ : second P (sweep P false v) = true := (hv [false,false]).trans u₂
  have hc₀ : second P (sweep P false w) = false := (hw [false,false]).trans h₂
  have hd : ∃ l, parity (P l) ≠ second P (P l) := by
    apply Classical.byContradiction
    intro h
    have hl (l : α) := Classical.byContradiction (fun g => h ⟨l,g⟩)
    exact Bool.false_ne_true (hc₀.symm.trans ((ha.ext_sweep hc hl false w).symm.trans ha₁))
  exact rank_three i j k cover hs h₁ ha hc (ha.nonzero_gen ha₁) (hc.nonzero_gen hc₁) hd hχ

/-- Transfer vanishes on translations, and these distinguish the two basis vectors. -/
theorem flat_transfer {χ : List α → Bool} (hχ : TokenCharacter P χ) :
    ∀ x w, transfer P χ (sweep P x w) = false := by
  obtain ⟨r,s,he⟩ := flat_span i j k cover hf hb hχ.transfer_char
  have hg (a b : Bool) : ((r && a) ^^ (s && b)) = false := by
    obtain ⟨m,⟨w,hw⟩,h₁,h₂⟩ := hf a b
    have ha : parity (sweep P false w) = a := (hw.2 [false]).trans h₁
    have hc : second P (sweep P false w) = b := (hw.2 [false,false]).trans h₂
    rw [← ha, ← hc, ← he]
    exact hχ.transfer_translates (realizes_step hw false).2
  intro x w
  rw [he, hg]

end Flat

namespace Flat

/-- The first two flips along the zero input. -/
def sig (P : Table α) (w : List α) := (parity w, second P w)

def update (r s : Bool) (t : Bool × Bool) :=
  (t.2, (r && t.1) ^^ (s && t.2))

/-- The relation is required on every production product, including the
ones not known to be bounded. -/
def Evolves (P : Table α) (r s : Bool) : Prop :=
  ∀ (l : List α) (x : Bool), sig P (sweep P x (l.flatMap P)) = update r s (sig P (l.flatMap P))

theorem evolution (i j k : α) (cover : ∀ l, l = i ∨ l = j ∨ l = k)
    (hf : FullProjection P) (hb : ∀ x w, shear P (sweep P x w) = false) :
    ∃ r s : Bool, Evolves P r s := by
  have hc := second_character hb
  have ht := flat_transfer i j k cover hf hb hc
  obtain ⟨r,s,he⟩ := flat_span i j k cover hf hb (hc.of_section ht)
  refine ⟨r,s,?_⟩
  intro l x
  rw [← sweep_double P false l]
  cases x
  · exact Prod.ext rfl (he _ _)
  · exact Prod.ext (xor_zero_eq _ _ (hb _ _)).symm
      ((xor_zero_eq _ _ (ht _ _)).symm.trans (he _ _))

def advance (r s : Bool) : Nat → Bool × Bool → Bool × Bool
  | 0, t => t
  | n+1, t => advance r s n (update r s t)

/-- All histories of the same length have the same two flips. -/
theorem sig_at {r s : Bool} (he : Evolves P r s) (l : List α) (xs : List Bool) :
    sig P (run P (l.flatMap P) xs) = advance r s xs.length (sig P (l.flatMap P)) := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    rw [run, sweep_stripe, ih, ← sweep_stripe, he]
    rfl

theorem product_translates {r s : Bool} (he : Evolves P r s) (l : List α) :
    ∃ u, Translates P (l.flatMap P) u :=
  ⟨fun n => (advance r s n (sig P (l.flatMap P))).1, fun xs => congrArg Prod.fst (sig_at he l xs)⟩

theorem recurrence {r s : Bool} (he : Evolves P r s) (hm : spectrum P m) (n : Nat) :
    m (n+3) = ((r && m (n+1)) ^^ (s && m (n+2))) := by
  obtain ⟨w,_,hw⟩ := spectrum_drop hm n
  have he' := he (stripe false w) false
  rw [← sweep_stripe] at he'
  have ha : parity (sweep P false w) = m (n+1) := hw [false]
  have hc : second P (sweep P false w) = m (n+2) := hw [false,false]
  have hd : second P (sweep P false (sweep P false w)) = m (n+3) := hw [false,false,false]
  rw [← ha, ← hc, ← hd]
  exact congrArg Prod.snd he'

private def live (P : Table α) (i : α) : Bool := decide (sig P (P i) ≠ (false,false))
private def count (P : Table α) (u : List α) : Nat := (u.filter (live P)).length

private theorem stripe_app (x : Bool) (u v : List α) :
    stripe x (u ++ v) = stripe x u ++ stripe (x ^^ parity u) v := by
  induction u generalizing x with
  | nil => simp [stripe]
  | cons i u ih => cases x <;> simp [stripe, ih]

private theorem count_app (P : Table α) (u v : List α) :
    count P (u ++ v) = count P u + count P v := by simp [count]

private theorem count_le (P : Table α) (u : List α) : count P u ≤ (u.flatMap P).length := by
  induction u with
  | nil => exact Nat.le_refl 0
  | cons i u ih =>
    rw [List.flatMap_cons, List.length_append]
    have h : count P [i] ≤ (P i).length := by
      cases hp : P i with
      | nil => simp [count, live, hp, sig, second, sweep]
      | cons => simp [count, List.filter_cons]; split <;> simp
    rw [show i :: u = [i] ++ u from rfl, count_app]
    exact Nat.add_le_add h ih

private theorem filter_sig (hb : ∀ x w, shear P (sweep P x w) = false) (u : List α) :
    sig P (u.flatMap P) = sig P ((u.filter (live P)).flatMap P) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.filter_cons]
    unfold sig at *
    have ha := congrArg Prod.fst ih
    have hc := congrArg Prod.snd ih
    dsimp only at ha hc
    split
    · rw [(second_character hb).flatMap_cons, (second_character hb).flatMap_cons,
          (parity_character P).flatMap_cons, (parity_character P).flatMap_cons, ha, hc]
    · rename_i h
      have ht : sig P (P i) = (false,false) := by simpa [live] using h
      have h₁ := congrArg Prod.fst ht
      have h₂ := congrArg Prod.snd ht
      simp only [sig] at h₁ h₂
      rw [(second_character hb).flatMap_cons, (parity_character P).flatMap_cons,
        h₁, h₂, Bool.false_xor, Bool.false_xor, ha, hc]

private theorem count_pos (hb : ∀ x w, shear P (sweep P x w) = false)
    (u : List α) (hu : sig P (u.flatMap P) ≠ (false,false)) : 0 < count P u := by
  apply Nat.pos_of_ne_zero
  intro h
  have he : u.filter (live P) = [] := List.length_eq_zero_iff.mp h
  apply hu
  rw [filter_sig hb, he]
  rfl


private theorem rot_nonzero :
    ∀ t : Bool × Bool, t ≠ (false,false) → update true true t ≠ (false,false) := by
  rintro ⟨a,b⟩
  cases a <;> cases b <;> decide

private theorem rotate_letter (he : Evolves P true true) (i : α) (x : Bool) :
    sig P ((stripe x (P i)).flatMap P) = update true true (sig P (P i)) := by
  rw [← sweep_stripe]
  simpa using he [i] x

private theorem live_child (hb : ∀ x w, shear P (sweep P x w) = false)
    (he : Evolves P true true) (i : α) (x : Bool) (hi : live P i = true) :
    0 < count P (stripe x (P i)) := by
  apply count_pos hb
  rw [rotate_letter he]
  exact rot_nonzero _ (of_decide_eq_true hi)

private theorem count_mono (hb : ∀ x w, shear P (sweep P x w) = false)
    (he : Evolves P true true) (u : List α) (x : Bool) :
    count P u ≤ count P (stripe x (u.flatMap P)) := by
  induction u generalizing x with
  | nil => exact Nat.le_refl 0
  | cons i u ih =>
    rw [List.flatMap_cons, stripe_app, count_app]
    have ht : count P [i] ≤ count P (stripe x (P i)) := by
      cases hi : live P i
      · simp [count, hi]
      · have h : count P [i] = 1 := by simp [count, hi]
        rw [h]
        exact live_child hb he i x hi
    rw [show i :: u = [i] ++ u from rfl, count_app]
    exact Nat.add_le_add ht (ih _)

private theorem max_attained (q : Nat → Prop) (B : Nat)
    (hw : ∃ n, q n) (hB : ∀ n, q n → n ≤ B) :
    ∃ n, q n ∧ ∀ k, q k → k ≤ n := by
  induction B with
  | zero =>
    obtain ⟨n,hn⟩ := hw
    exact ⟨n, hn, fun k hk => Nat.le_trans (hB k hk) (Nat.zero_le n)⟩
  | succ B ih =>
    by_cases h : q (B+1)
    · exact ⟨_, h, hB⟩
    · apply ih
      intro k hk
      have hne : k ≠ B+1 := fun he => h (he ▸ hk)
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (hB k hk) hne)

/-- Restrict to expanded products whose entire future stays within one fixed
physical bound. This family is closed under either section. -/
private def valid (P : Table α) (B : Nat) (u : List α) :=
  ∀ xs, (run P (u.flatMap P) xs).length ≤ B

private def good (P : Table α) (B N : Nat) (i : α) : Prop :=
  live P i = true ∧ ∃ u, valid P B u ∧ count P u = N ∧ i ∈ u

private theorem maximal (hf : FullProjection P)
    (hb : ∀ x w, shear P (sweep P x w) = false) :
    ∃ B N, (∀ u, valid P B u → count P u ≤ N) ∧ ∃ i, good P B N i := by
  obtain ⟨m,⟨w,hbnd,ht⟩,hm,_⟩ := hf true false
  obtain ⟨B,hB⟩ := hbnd
  have hw : valid P B (stripe false w) := by
    intro xs
    rw [← sweep_stripe]
    exact hB (false :: xs)
  let q := fun n => ∃ u, valid P B u ∧ count P u = n
  have hbound (n) (hn : q n) : n ≤ B := by
    obtain ⟨u,hu,rfl⟩ := hn
    exact Nat.le_trans (count_le P u) (hu [])
  obtain ⟨N,⟨u,hu,he⟩,hmax⟩ := max_attained q B ⟨_,_,hw,rfl⟩ hbound
  have hpos : 0 < count P (stripe false w) := by
    apply count_pos hb
    rw [← sweep_stripe]
    intro h
    have ha : parity (sweep P false w) = true := (ht [false]).trans hm
    exact Bool.false_ne_true ((congrArg Prod.fst h).symm.trans ha)
  have hpos' : 0 < count P u := he.symm ▸
    Nat.lt_of_lt_of_le hpos (hmax _ ⟨_, hw, rfl⟩)
  have hn : u.filter (live P) ≠ [] := List.length_pos_iff.mp hpos'
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨hi, hl⟩ := List.mem_filter.mp hi
  exact ⟨B, N, fun v hv => hmax _ ⟨v,hv,rfl⟩, i, hl, u, hu, he, hi⟩

/-- At maximal live count every active letter has exactly one active child in
each stripe. The child occurs at maximal count as well. -/
private theorem child_at_max (hb : ∀ x w, shear P (sweep P x w) = false)
    (he : Evolves P true true) {B N : Nat}
    (hmax : ∀ u, valid P B u → count P u ≤ N)
    {i : α} (hi : good P B N i) (x : Bool) :
    count P (stripe x (P i)) = 1 ∧
      ∃ j, good P B N j ∧ sig P (P j) = update true true (sig P (P i)) := by
  obtain ⟨hl,w,hw,hn,hi⟩ := hi
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hi
  let y := x ^^ parity (u.flatMap P)
  let a := stripe y (u.flatMap P)
  let b := stripe (x ^^ parity (P i)) (v.flatMap P)
  let c := stripe x (P i)
  have hv : valid P B (a ++ c ++ b) := by
    intro xs
    have h := hw (y :: xs)
    rw [run, sweep_stripe, List.flatMap_append, List.flatMap_cons, stripe_app,
      show (y ^^ parity (u.flatMap P)) = x from
        (by decide : ∀ d e : Bool, (d ^^ e ^^ e) = d) _ _, stripe_app] at h
    rw [List.append_assoc]
    exact h
  have h₁ : count P u ≤ count P a := count_mono hb he _ _
  have h₂ : count P v ≤ count P b := count_mono hb he _ _
  have h₃ : 0 < count P c := live_child hb he i x hl
  have h₄ : count P [i] = 1 := by simp [count,hl]
  have h₅ := hmax _ hv
  rw [count_app, count_app] at h₅
  rw [count_app, show i :: v = [i] ++ v from rfl, count_app] at hn
  have hlen : count P c = 1 := by omega
  refine ⟨hlen,?_⟩
  obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp hlen
  have hm : j ∈ c.filter (live P) := by rw [hj]; simp
  obtain ⟨hjm,hjl⟩ := List.mem_filter.mp hm
  refine ⟨j,⟨hjl,_,hv,?_,?_⟩,?_⟩
  · rw [count_app, count_app]; omega
  · simp [hjm]
  · have hs := filter_sig hb c
    rw [hj, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hs
    exact hs.symm.trans (rotate_letter he i x)


private theorem rot_distinct (t : Bool × Bool) (ht : t ≠ (false,false)) :
    t ≠ update true true t ∧ t ≠ update true true (update true true t) ∧
    update true true t ≠ update true true (update true true t) := by
  rcases t with ⟨a,b⟩
  revert ht
  cases a <;> cases b <;> decide

private theorem three_cover (i j k : α) (cover : ∀ l, l = i ∨ l = j ∨ l = k)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ l, l = a ∨ l = b ∨ l = c := by
  intro l
  have h₁ := cover a
  have h₂ := cover b
  have h₃ := cover c
  have h₄ := cover l
  clear cover
  grind

private theorem stripe_lengths (u : List α) :
    (stripe false u).length + (stripe true u).length = u.length := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [stripe]; omega

/-- A primitive quadratic would rotate the three nonzero pairs. At a maximal
live count all three occur, leaving no spare letter for an odd production. -/
theorem no_primitive (i j k : α) (cover : ∀ l, l = i ∨ l = j ∨ l = k)
    (hf : FullProjection P) (hb : ∀ x w, shear P (sweep P x w) = false) :
    ¬Evolves P true true := by
  intro he
  obtain ⟨B,N,hmax,a,ha⟩ := maximal hf hb
  obtain ⟨b,hb',hab⟩ := (child_at_max hb he hmax ha false).2
  obtain ⟨c,hc,hbc⟩ := (child_at_max hb he hmax hb' false).2
  rw [hab] at hbc
  obtain ⟨h₁,h₂,h₃⟩ := rot_distinct (sig P (P a)) (of_decide_eq_true ha.1)
  have hcov := three_cover i j k cover (a := a) (b := b) (c := c)
    (fun e => h₁ (by rw [← hab, e]))
    (fun e => h₂ (by rw [← hbc, e]))
    (fun e => h₃ (by rw [← hbc, ← hab, e]))
  have hg (l) : good P B N l := by
    rcases hcov l with h|h|h
    · exact h.symm ▸ ha
    · exact h.symm ▸ hb'
    · exact h.symm ▸ hc
  have hcount (w : List α) : count P w = w.length := by
    unfold count
    rw [List.filter_eq_self.mpr (fun l _ => (hg l).1)]
  have even (l : α) : parity (P l) = false := by
    have hs (x : Bool) : (stripe x (P l)).length = 1 := by
      rw [← hcount]
      exact (child_at_max hb he hmax (hg l) x).1
    unfold parity
    rw [← stripe_lengths, hs, hs]
    rfl
  obtain ⟨m,⟨w,_,hw⟩,h₁,_⟩ := hf true false
  have hn : parity (sweep P false w) = true := (hw [false]).trans h₁
  obtain ⟨l,hl⟩ := (parity_character P).nonzero_gen hn
  exact Bool.false_ne_true ((even l).symm.trans hl)

end Flat

/-- Every suffix of this table satisfies a common recurrence of degree two. -/
theorem flat_recurrence (i j k : α) (cover : ∀ l, l = i ∨ l = j ∨ l = k)
    (hf : FullProjection P) (hb : ∀ x w, shear P (sweep P x w) = false) :
    ∃ r s : Bool, ∀ u, spectrum P u → ∀ n, u (n+3) = ((r && u (n+1)) ^^ (s && u (n+2))) := by
  obtain ⟨r,s,he⟩ := Flat.evolution i j k cover hf hb
  exact ⟨r,s,fun _ hu n => Flat.recurrence he hu n⟩

/-- Full projection and zero shear force one of the three maximal spaces. -/
theorem upper_three_flat (i j k : α) (cover : ∀ l, l = i ∨ l = j ∨ l = k)
    (hf : FullProjection P) (hb : ∀ x w, shear P (sweep P x w) = false) :
    (∀ m, spectrum P m → space .V m) ∨
    (∀ m, spectrum P m → space .VI m) ∨
    (∀ m, spectrum P m → space .VII m) := by
  obtain ⟨r,s,he⟩ := Flat.evolution i j k cover hf hb
  cases r <;> cases s
  · left
    intro u hu n
    exact Flat.recurrence he hu n
  · right; left
    intro u hu n
    simpa using Flat.recurrence he hu n
  · right; right
    intro u hu n
    simpa using Flat.recurrence he hu n
  · exact False.elim (Flat.no_primitive i j k cover hf hb he)

end ClockSpectra
