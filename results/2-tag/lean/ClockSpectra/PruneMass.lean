import ClockSpectra.Streams

/-!
# Pruning by integer weights

No spectral theory is required to check a pruning witness. The two
successors partition the weighted productions. Iteration of the resulting
inequality is the fair-input first moment estimate without denominators.
-/
namespace ClockSpectra.Prune
variable {α : Type} {P : Table α} {w : List α} {q r : α → Nat}

def mass (q : α → Nat) : List α → Nat
  | [] => 0
  | i :: u => q i + mass q u

def applyM (P : Table α) (q : α → Nat) (i : α) := mass q (P i)

theorem mass_append (q : α → Nat) (u v : List α) :
    mass q (u ++ v) = mass q u + mass q v := by
  induction u <;> simp_all [mass,Nat.add_assoc]

theorem split (P : Table α) (q : α → Nat) (w : List α) :
    mass q (sweep P false w) + mass q (sweep P true w) = mass (applyM P q) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [sweep,Bool.false_eq_true,ite_false,ite_true,mass_append,mass]
    rw [← ih]
    unfold applyM
    omega

theorem mass_upper (w : List α) {B : Nat} (hb : ∀ i, q i ≤ B) :
    mass q w ≤ w.length * B := by
  induction w with
  | nil => simp [mass]
  | cons i w ih => simp only [mass,List.length_cons,Nat.succ_mul]; specialize hb i; omega

theorem scale (n : Nat) (q : α → Nat) (w : List α) :
    mass (fun i => n * q i) w = n * mass q w := by
  induction w <;> simp_all [mass,Nat.mul_add]

theorem two_le (w : List α) (h : ∀ i, 2*q i ≤ applyM P q i) :
    2 * mass q w ≤ mass (applyM P q) w := by
  induction w with
  | nil => simp [mass]
  | cons i w ih => simp only [mass]; specialize h i; omega

/-- An upstream nondecreasing weight and a downstream weight receiving
one unit per upstream unit at every step. -/
def Drift (P : Table α) (q r : α → Nat) : Prop :=
  ∀ i, 2*q i + r i ≤ applyM P q i ∧ 2*r i ≤ applyM P r i

private theorem drift_word (h : Drift P q r) (w : List α) :
    2*mass q w + mass r w ≤ mass (applyM P q) w := by
  induction w with
  | nil => simp [mass]
  | cons i w ih => simp only [mass]; have := (h i).1; omega

theorem drift_bound (h : Drift P q r) (n B : Nat) (w : List α)
    (hb : ∀ xs, mass q (run P w xs) ≤ B) :
    2 * mass q w + n * mass r w ≤ 2 * B := by
  induction n generalizing w with
  | zero => have h0 : mass q w ≤ B := hb []; omega
  | succ n ih =>
    have h0 := ih (sweep P false w) (fun xs => hb (false :: xs))
    have h1 := ih (sweep P true w) (fun xs => hb (true :: xs))
    have hq := drift_word h w
    have hr := Nat.mul_le_mul_left n (two_le w (P := P) (fun i => (h i).2))
    rw [← split P q] at hq
    rw [← split P r,Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm n 2,Nat.mul_assoc] at hr
    rw [Nat.succ_mul n]
    omega

theorem drift_zero (h : Drift P q r) {C : Nat} (hq : ∀ i, q i ≤ C)
    (hw : Bounded P w) : mass r w = 0 := by
  obtain ⟨B,hb⟩ := hw
  have H := drift_bound h (2*(B*C)+1) (B*C) w
    (fun xs => Nat.le_trans (mass_upper _ hq) (Nat.mul_le_mul_right C (hb xs)))
  by_cases h0 : mass r w = 0
  · exact h0
  · have := Nat.le_mul_of_pos_right (2*(B*C)+1) (show 0 < mass r w by omega)
    omega

theorem drift_unbounded (h : Drift P q r) {C : Nat} (hq : ∀ i, q i ≤ C)
    {i} (hi : 0 < r i) : ¬ Bounded P [i] := by
  intro hb
  have hz := drift_zero h hq hb
  simp [mass] at hz
  omega

/-- A vector strictly expanded on its support forces every letter in
that support to be unbounded. -/
theorem expands_unbounded (h : ∀ i, 0 < q i → 2*q i < applyM P q i)
    {C : Nat} (hq : ∀ i, q i ≤ C) {i} (hi : 0 < q i) : ¬ Bounded P [i] := by
  have dr : Drift P (fun j => C*q j) q := by
    intro j
    change 2 * (C * q j) + q j ≤ mass _ (P j) ∧ 2*q j ≤ applyM P q j
    rw [scale,Nat.mul_left_comm]
    change C * (2 * q j) + q j ≤ C * applyM P q j ∧ _
    by_cases hz : q j = 0
    · simp [hz]
    have hj := h j (by omega)
    have mul := Nat.mul_le_mul_left C hj
    rw [Nat.mul_succ] at mul
    specialize hq j
    omega
  exact drift_unbounded dr (C := C*C) (fun j => Nat.mul_le_mul_left C (hq j)) hi


/-- Strict contraction may be required only on the letters that remain
available in bounded words. This allows pruning before the test. -/
def Contracts (P : Table α) (q : α → Nat) : Prop :=
  ∀ i, Bounded P [i] → applyM P q i < 2*q i

theorem decreasing_child (h : Contracts P q) (hw : Bounded P w) (hne : w ≠ []) :
    ∃ x, mass q (sweep P x w) < mass q w := by
  have hall : mass (applyM P q) w < 2*mass q w := by
    induction w with
    | nil => contradiction
    | cons i w ih =>
      have h' := bounded_letters.mp hw
      have hi := h i (h' i (by simp))
      simp only [mass]
      by_cases he : w = []
      · subst w
        simp [mass,hi]
      · have hl := ih (bounded_letters.mpr (fun j hj => h' j (by simp [hj]))) he
        omega
  rw [← split] at hall
  by_cases hl : mass q (sweep P false w) < mass q w
  · exact ⟨false,hl⟩
  · exact ⟨true,by omega⟩

theorem finite_tail (h : Contracts P q) {m : Mask} (hw : Realizes P w m) :
    ∃ k, k ≤ mass q w ∧ ∀ n, m (k+n) = false := by
  suffices ∀ t, mass q w ≤ t → ∃ k, k ≤ t ∧ ∀ n, m (k+n) = false from this _ (Nat.le_refl _)
  intro t
  induction t generalizing w m with
  | _ =>
    intro ht
    by_cases hne : w = []
    · subst w
      refine ⟨0,Nat.zero_le _,fun n => ?_⟩
      simpa using (hw.2 (List.replicate n false)).symm
    · obtain ⟨x,hx⟩ := decreasing_child h hw.1 hne
      first
      | omega
      | rename_i t ih
        obtain ⟨k,hk,hs⟩ := ih (realizes_step hw x) (by omega)
        exact ⟨k+1,by omega,fun n => by simpa only [Nat.succ_add,shift] using hs n⟩

private theorem even_nonempty {u : List α} (he : ∀ i, Bounded P [i] → P i ≠ [])
    (hb : Bounded P u) (hu : u ≠ []) (hz : parity u = false) (x : Bool) :
    sweep P x u ≠ [] := by
  match u with
  | [] => contradiction
  | [i] => simp at hz
  | i :: j :: u =>
    have hi := he i (bounded_letters.mp hb _ (by simp))
    have hj := he j (bounded_letters.mp hb _ (by simp))
    cases x <;> simp [sweep, hi,hj]

theorem zero_empty (h : Contracts P q) (he : ∀ i, Bounded P [i] → P i ≠ [])
    (hw : Realizes P w zero) : w = [] := by
  suffices ∀ t, mass q w ≤ t → w = [] from this _ (Nat.le_refl _)
  intro t
  induction t generalizing w with
  | _ =>
    intro ht
    by_cases hne : w = []
    · exact hne
    · obtain ⟨x,hx⟩ := decreasing_child h hw.1 hne
      first
      | omega
      | rename_i t ih
        have hs : Realizes P (sweep P x w) zero := realizes_step hw x
        exact False.elim (even_nonempty he hw.1 hne (hw.2 []) x (ih hs (by omega)))

theorem contracting_class (h : Contracts P q) (he : ∀ i, Bounded P [i] → P i ≠ []) :
    HasClass P .I := by
  intro m
  change _ ↔ ∀ n, m n = false
  constructor
  · intro hm
    have hz : m = zero := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨u,hu⟩ := spectrum_pulse hm hn
      have hem : sweep P false u = [] := zero_empty h he (realizes_step hu false)
      cases u with
      | nil => exact Bool.false_ne_true (hu.2 [])
      | cons i w =>
        have hi := he i (bounded_letters.mp hu.1 i (by simp))
        simp [sweep,hi] at hem
    exact fun n => congrFun hz n
  · intro hz
    rw [show m = zero from funext hz]
    exact spectrum_zero P


def letters (n : Nat) := List.ofFn (fun i : Fin n => i)

theorem mem_letters {n : Nat} (i : Fin n) : i ∈ letters n :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

theorem mass_member {i : α} (h : i ∈ w) (q : α → Nat) : q i ≤ mass q w := by
  induction w with
  | nil => simp at h
  | cons j w ih =>
    simp only [List.mem_cons] at h
    rw [mass]
    rcases h with rfl|h
    · omega
    · specialize ih h
      omega

variable {n : Nat}

def checkDrift (P : Table (Fin n)) (q r : Fin n → Nat) : Bool :=
  (letters n).all fun i => decide (2*q i + r i ≤ applyM P q i ∧ 2*r i ≤ applyM P r i)

theorem checkDrift_sound {P : Table (Fin n)} {q r : Fin n → Nat}
    (h : checkDrift P q r = true) {i} (hi : 0 < r i) : ¬ Bounded P [i] :=
  drift_unbounded (fun j => of_decide_eq_true (List.all_eq_true.mp h j (mem_letters j)))
    (fun j => mass_member (mem_letters j) q) hi

def checkExpansion (P : Table (Fin n)) (q : Fin n → Nat) : Bool :=
  (letters n).all fun i => decide (0 < q i → 2*q i < applyM P q i)

theorem checkExpansion_sound {P : Table (Fin n)} {q : Fin n → Nat}
    (h : checkExpansion P q = true) {i} (hi : 0 < q i) : ¬ Bounded P [i] :=
  expands_unbounded (fun j => of_decide_eq_true (List.all_eq_true.mp h j (mem_letters j)))
    (fun j => mass_member (mem_letters j) q) hi

def checkContraction (P : Table (Fin n)) (q : Fin n → Nat) : Bool :=
  (letters n).all fun i => decide (P i ≠ [] ∧ applyM P q i < 2*q i)

theorem checkContraction_sound {P : Table (Fin n)} {q : Fin n → Nat}
    (h : checkContraction P q = true) : HasClass P .I := by
  have hall (i : Fin n) : P i ≠ [] ∧ applyM P q i < 2*q i :=
    of_decide_eq_true (List.all_eq_true.mp h i (mem_letters i))
  exact contracting_class (q := q) (fun i _ => (hall i).2) (fun i _ => (hall i).1)

end ClockSpectra.Prune

