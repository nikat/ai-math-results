import ClockSpectra.Streams

/-!
# The delay obstruction to translating products

On streams over the two-element field, multiplication by 1 + Z adds a
one-bit delay. A common direction suffices for a whole product. In the
inverse direction the same equation is read from output to input.
-/

namespace ClockSpectra

def diff (m : Mask) : Mask := add m (prepend false m)

def iterate : Nat → Mask → Mask
  | 0, m => m
  | n+1, m => diff (iterate n m)

theorem iterate_add (n k : Nat) (m : Mask) :
    iterate (n+k) m = iterate k (iterate n m) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg diff ih

/-- The last nonzero coefficient of the n-fold difference of a pulse is n. -/
theorem iterate_pulse_last (n : Nat) :
    iterate n pulse n = true ∧ ∀ k, n < k → iterate n pulse k = false := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    rintro (_|k) h
    · omega
    · rfl
  | succ n ih =>
    constructor
    · change (iterate n pulse (n+1) ^^ iterate n pulse n) = true
      simp [ih.1,ih.2 _ (Nat.lt_succ_self n)]
    · rintro (_|k) h
      · omega
      · change (iterate n pulse (k+1) ^^ iterate n pulse k) = false
        rw [ih.2 _ (by omega), ih.2 _ (by omega)]
        rfl

theorem iterate_pulse (n : Nat) (h : iterate n pulse = pulse) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    have e := (iterate_pulse_last (n+1)).1
    rw [h] at e
    exact (Bool.false_ne_true e).elim

/-- Equality of the input and output differences, up to a power of 1 + Z.
The mode is true for forward difference and false for its inverse. -/
def Linear {α : Type} (P : Table α) (w : List α) (mode : Bool) (n : Nat) : Prop :=
  ∀ p q, if mode then
    add (action P w p) (action P w q) = iterate n (add p q)
  else
    add p q = iterate n (add (action P w p) (action P w q))

variable {α : Type} {P : Table α} {u v w : List α} {mode : Bool} {n k : Nat} {m : Mask}

theorem Linear.append (hu : Linear P u mode n) (hv : Linear P v mode k) :
    Linear P (u ++ v) mode (n + k) := by
  intro p q
  have tu := hu p q
  have tv := hv (action P u p) (action P u q)
  rw [action_append,action_append]
  cases mode <;> simp only [Bool.false_eq_true, ite_false, ite_true] at *
  · rw [Nat.add_comm n k, iterate_add, ← tv, ← tu]
  · rw [iterate_add, ← tu, ← tv]

private theorem pair_of_translates (h : Translates P w m) (p q : Mask) :
    add (action P w p) (action P w q) = add p q := by
  funext i
  simp only [add, action, h (history p i), h (history q i), history_length]
  exact (by decide : ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b)) _ _ _

theorem Linear.of_translates (h : Translates P w m) (mode : Bool) :
    Linear P w mode 0 := by
  intro p q
  cases mode
  · exact (pair_of_translates h p q).symm
  · exact pair_of_translates h p q

theorem Linear.nil (P : Table α) (mode : Bool) : Linear P [] mode 0 :=
  Linear.of_translates (realizes_nil P).2 mode

theorem Linear.eq_zero_of_translates (hw : Linear P w mode n) (h : Translates P w m) :
    n = 0 := by
  have e := hw pulse zero
  have hz : add pulse zero = pulse := by funext i; simp [add, zero]
  rw [pair_of_translates h, hz] at e
  apply iterate_pulse
  cases mode <;> simp at e <;> exact e.symm

theorem Linear.not_translates (hw : Linear P w mode n) (hn : 0 < n) (m : Mask) :
    ¬ Translates P w m :=
  fun h => (Nat.ne_of_gt hn) (hw.eq_zero_of_translates h)

/-- The exponent of a product is the sum of the exponents of its tokens. -/
theorem Linear.flatMap {β : Type} (block : β → List α) (weight : β → Nat)
    (h : ∀ i, Linear P (block i) mode (weight i)) (indices : List β) :
    Linear P (indices.flatMap block) mode (indices.map weight).sum := by
  induction indices with
  | nil => exact Linear.nil _ _
  | cons i is ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons]
    exact (h i).append ih

/-- A translating product contains no positive-exponent token. -/
theorem Linear.tokens_zero {β : Type} {block : β → List α} {weight : β → Nat}
    (h : ∀ i, Linear P (block i) mode (weight i)) {indices : List β}
    (ht : Translates P (indices.flatMap block) m) : ∀ i ∈ indices, weight i = 0 := by
  have e := (Linear.flatMap block weight h indices).eq_zero_of_translates ht
  clear ht
  induction indices with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons, List.sum_cons] at e
    rw [List.forall_mem_cons]
    exact ⟨by omega, ih (by omega)⟩

/-- Flip state seen immediately before reading bit n. -/
def flipAt (P : Table α) (w : List α) (p : Mask) (n : Nat) :=
  parity (run P w (history p n))

/-- Sufficient local equation for a single forward or inverse factor.
Only the differences of the two state trajectories are prescribed. -/
theorem Linear.of_flip_difference (η : Bool)
    (step : ∀ (p q : Mask) (i : Nat),
      (flipAt P w p (i+1) ^^ flipAt P w q (i+1)) =
      ((p i ^^ q i) ^^ (η && (flipAt P w p i ^^ flipAt P w q i)))) :
    Linear P w (!η) 1 := by
  have base (p : Mask) : flipAt P w p 0 = parity w := by simp [flipAt,history,run]
  intro p q
  have hs (i : Nat) := step p q i
  have out (r : Mask) (i : Nat) : action P w r i = (r i ^^ flipAt P w r i) := rfl
  have init : add (action P w p) (action P w q) 0 = add p q 0 := by
    simp only [add, out, base]
    exact (by decide : ∀ x y z : Bool, ((x ^^ z) ^^ (y ^^ z)) = (x ^^ y)) _ _ _
  cases η
  · change add (action P w p) (action P w q) = diff (add p q)
    funext i
    cases i with
    | zero => simpa [diff,prepend,add] using init
    | succ i =>
      have e : (flipAt P w p (i+1) ^^ flipAt P w q (i+1)) = (p i ^^ q i) := by
        simpa using hs i
      simp only [diff,add,prepend,out]
      rw [← e]
      exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
        ((a ^^ c) ^^ (b ^^ d))) _ _ _ _
  · change add p q = diff (add (action P w p) (action P w q))
    funext i
    cases i with
    | zero => simpa [diff,prepend,add] using init.symm
    | succ i =>
      have e : (flipAt P w p (i+1) ^^ flipAt P w q (i+1)) =
          ((p i ^^ flipAt P w p i) ^^ (q i ^^ flipAt P w q i)) := by
        rw [hs i,Bool.true_and]
        exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
          ((a ^^ c) ^^ (b ^^ d))) _ _ _ _
      simp only [diff,add,prepend,out]
      rw [← e]
      exact (by decide : ∀ a b c d : Bool, (a ^^ c) =
        (((a ^^ b) ^^ (c ^^ d)) ^^ (b ^^ d))) _ _ _ _

/-- The affine two-state update from the two-mark case. The offset may
even vary with time, provided it is independent of the input stream. -/
theorem Linear.of_flip_update (η : Bool) (θ : Mask)
    (step : ∀ (p : Mask) (i : Nat),
      flipAt P w p (i+1) = (p i ^^ (η && flipAt P w p i) ^^ θ i)) :
    Linear P w (!η) 1 := by
  apply Linear.of_flip_difference η
  intro p q i
  rw [step p i, step q i]
  exact (by decide : ∀ a b c d e f : Bool,
    ((a ^^ (e && b) ^^ f) ^^ (c ^^ (e && d) ^^ f)) =
      ((a ^^ c) ^^ (e && (b ^^ d)))) _ _ _ _ _ _

/-- The single marked source between two lower translations. In the
notation of the paper, L and W are the exponents of the lower token at
the two ends and l, v are the section exponents of the source. -/
theorem Linear.of_sandwich (ν r : Bool) (l v : Bool → Bool)
    (different : (l false ^^ l true) ≠ (v false ^^ v true))
    (L W : Mask → Mask)
    (L₀ : ∀ p q, L p 0 = L q 0) (W₀ : ∀ p q, W p 0 = W q 0)
    (output : ∀ p i, flipAt P w p i = (L p i ^^ r ^^ W p i))
    (left : ∀ p i, L p (i+1) = ((ν && L p i) ^^ l (p i ^^ L p i)))
    (right : ∀ p i, W p (i+1) = ((ν && W p i) ^^ v (p i ^^ L p i))) :
    Linear P w (!(ν ^^ (l false ^^ l true))) 1 := by
  let offset := ((ν && r) ^^ r ^^ l false ^^ v false)
  have mixed (b : Bool) : (l b ^^ v b) = (b ^^ (l false ^^ v false)) := by
    cases b
    · simp
    · exact (by decide : ∀ a b c d : Bool, (a ^^ b) ≠ (c ^^ d) →
        (b ^^ d) = (true ^^ (a ^^ c))) _ _ _ _ different
  have update (p : Mask) (i : Nat) :
      flipAt P w p (i+1) =
        ((ν && flipAt P w p i) ^^ (p i ^^ L p i) ^^ offset) := by
    rw [output, output, left, right]
    have shuffle : ∀ a b c d e f : Bool,
        (((a && b) ^^ d) ^^ c ^^ ((a && e) ^^ f)) =
        ((a && (b ^^ c ^^ e)) ^^ (d ^^ f) ^^ ((a && c) ^^ c)) := by decide
    rw [shuffle, mixed]
    unfold offset
    exact (by decide : ∀ a b c d e f : Bool,
      (a ^^ (b ^^ (c ^^ d)) ^^ (e ^^ f)) = (a ^^ b ^^ (e ^^ f ^^ c ^^ d))) _ _ _ _ _ _
  apply Linear.of_flip_difference
  intro p q i
  rw [update,update]
  cases hl : (l false ^^ l true) with
  | false =>
    have constant (x y : Bool) : l x = l y := by
      cases x <;> cases y <;> grind
    have equalL (j : Nat) : L p j = L q j := by
      induction j with
      | zero => exact L₀ _ _
      | succ j ih =>
        rw [left,left,ih,constant (p j ^^ L q j) (q j ^^ L q j)]
    rw [equalL,Bool.xor_false]
    exact (by decide : ∀ a b c d e f g : Bool,
      (((a && b) ^^ (c ^^ d) ^^ e) ^^ ((a && f) ^^ (g ^^ d) ^^ e)) =
       ((c ^^ g) ^^ (a && (b ^^ f)))) _ _ _ _ _ _ _
  | true =>
    have constant (x y : Bool) : v x = v y := by
      cases x <;> cases y <;> grind
    have equalW (j : Nat) : W p j = W q j := by
      induction j with
      | zero => exact W₀ _ _
      | succ j ih =>
        rw [right,right,ih,constant (p j ^^ L p j) (q j ^^ L q j)]
    have dl : (L p i ^^ L q i) = (flipAt P w p i ^^ flipAt P w q i) := by
      rw [output,output,equalW]
      exact (by decide : ∀ a b c d : Bool,
        (a ^^ b) = ((a ^^ c ^^ d) ^^ (b ^^ c ^^ d))) _ _ _ _
    have combine : ∀ a b c d e f g h : Bool,
      (((a && b) ^^ (c ^^ d) ^^ e) ^^ ((a && f) ^^ (g ^^ h) ^^ e)) =
       ((c ^^ g) ^^ (a && (b ^^ f)) ^^ (d ^^ h)) := by decide
    rw [combine,dl]
    exact (by decide : ∀ a b c : Bool, (a ^^ (b && c) ^^ c) =
      (a ^^ ((b ^^ true) && c))) _ _ _

end ClockSpectra
