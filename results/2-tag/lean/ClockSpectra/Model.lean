import ClockSpectra.Defs

/-! Closure properties of bounded, input-independent XOR blocks. -/
namespace ClockSpectra
variable {α : Type} {P : Table α} {w v : List α} {m k : Mask}

@[simp] theorem parity_nil : parity ([] : List α) = false := rfl

@[simp] theorem parity_cons (i : α) (w : List α) : parity (i :: w) = !parity w := by
  apply Bool.eq_iff_iff.mpr
  simp [parity]
  omega

theorem parity_append (u v : List α) : parity (u ++ v) = (parity u ^^ parity v) := by
  induction u with
  | nil => simp
  | cons i u ih => simp [ih]

theorem sweep_append (P : Table α) (x : Bool) (u v : List α) :
    sweep P x (u ++ v) = sweep P x u ++ sweep P (x ^^ parity u) v := by
  induction u generalizing x with
  | nil => simp [sweep]
  | cons i u ih => cases x <;> simp [sweep, ih, List.append_assoc]

/-- The bits entering a second block are the successive outputs of the first. -/
def feed (P : Table α) (w : List α) : List Bool → List Bool
  | [] => []
  | x :: xs => (x ^^ parity w) :: feed P (sweep P x w) xs

@[simp] theorem feed_length (P : Table α) (w : List α) (xs : List Bool) :
    (feed P w xs).length = xs.length := by
  induction xs generalizing w <;> simp_all [feed]

theorem run_append (P : Table α) (u v : List α) (xs : List Bool) :
    run P (u ++ v) xs = run P u xs ++ run P v (feed P u xs) := by
  induction xs generalizing u v with
  | nil => rfl
  | cons x xs ih => simp only [run, sweep_append, feed, ih]

theorem feed_surjective (P : Table α) (u : List α) (ys : List Bool) :
    ∃ xs, feed P u xs = ys := by
  induction ys generalizing u with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
    obtain ⟨xs,h⟩ := ih (sweep P (y ^^ parity u) u)
    exact ⟨(y ^^ parity u) :: xs, by simp [feed, h]⟩

theorem bounded_append : Bounded P (w ++ v) ↔ Bounded P w ∧ Bounded P v := by
  constructor
  · rintro ⟨B,h⟩
    simp only [run_append, List.length_append] at h
    refine ⟨⟨B,fun xs => ?_⟩, ⟨B,fun ys => ?_⟩⟩
    · specialize h xs; omega
    · obtain ⟨xs,rfl⟩ := feed_surjective P w ys
      specialize h xs; omega
  · rintro ⟨⟨A,ha⟩,⟨B,hb⟩⟩
    refine ⟨A+B, fun xs => ?_⟩
    rw [run_append,List.length_append]
    exact Nat.add_le_add (ha _) (hb _)

theorem realizes_add (h : Realizes P w m) (g : Realizes P v k) :
    Realizes P (w ++ v) (add m k) := by
  refine ⟨bounded_append.mpr ⟨h.1,g.1⟩,fun xs => ?_⟩
  rw [run_append, parity_append, h.2, g.2, feed_length]
  rfl

@[simp] theorem run_nil_word (P : Table α) (xs : List Bool) : run P [] xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem realizes_nil (P : Table α) : Realizes P [] zero :=
  ⟨⟨0, fun xs => by simp⟩,fun xs => by simp [zero]⟩

theorem spectrum_zero (P : Table α) : spectrum P zero := ⟨[],realizes_nil P⟩

theorem spectrum_add (hm : spectrum P m) (hk : spectrum P k) : spectrum P (add m k) := by
  obtain ⟨u,h⟩ := hm
  obtain ⟨v,g⟩ := hk
  exact ⟨_,realizes_add h g⟩

theorem realizes_step (h : Realizes P w m) (x : Bool) :
    Realizes P (sweep P x w) (shift m) := by
  obtain ⟨⟨B,hb⟩,ht⟩ := h
  exact ⟨⟨B,fun xs => hb (x :: xs)⟩,fun xs => ht (x :: xs)⟩

theorem spectrum_shift (h : spectrum P m) : spectrum P (shift m) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨_,realizes_step hu false⟩

theorem realizes_iff :
    Realizes P w m ↔ parity w = m 0 ∧ ∀ x, Realizes P (sweep P x w) (shift m) := by
  constructor
  · exact fun h => ⟨h.2 [],realizes_step h⟩
  · rintro ⟨hp,h⟩
    obtain ⟨A,ha⟩ := (h false).1
    obtain ⟨B,hb⟩ := (h true).1
    refine ⟨⟨w.length+A+B,?_⟩,?_⟩
    · rintro (_|⟨x,xs⟩)
      · simp [run]; omega
      · cases x <;> simp only [run] <;> specialize ha xs <;> specialize hb xs <;> omega
    · rintro (_|⟨x,xs⟩)
      · exact hp
      · exact (h x).2 xs

def stripe (x : Bool) : List α → List α
  | [] => []
  | i :: u => if x then stripe false u else i :: stripe true u

theorem sweep_stripe (P : Table α) (x : Bool) (u : List α) :
    sweep P x u = (stripe x u).flatMap P := by
  induction u generalizing x with
  | nil => rfl
  | cons i u ih => cases x <;> simp [sweep,stripe,ih]

def double (u : List α) := u.flatMap (fun i => [i,i])

theorem sweep_double (P : Table α) (x : Bool) (u : List α) :
    sweep P x (double u) = u.flatMap P := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change sweep P x (i :: i :: double u) = _
    cases x <;> simp_all [sweep]

theorem double_length (u : List α) : (double u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change (i :: i :: double u).length = _
    simp [ih,Nat.mul_add]

theorem spectrum_clear (h : spectrum P m) : spectrum P (prepend false (shift m)) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨double (stripe false u),realizes_iff.mpr ⟨?_,?_⟩⟩
  · simp [parity,double_length,prepend]
  · intro x
    rw [sweep_double,← sweep_stripe]
    exact realizes_step hu false

theorem spectrum_drop (h : spectrum P m) (i : Nat) : spectrum P (fun j => m (i+j)) := by
  induction i with
  | zero => simpa using h
  | succ i ih => simp only [Nat.succ_add]; exact spectrum_shift ih

theorem spectrum_pulse (h : spectrum P m) (hne : m ≠ zero) : spectrum P pulse := by
  have : ∃ i, m i = true := by
    apply Classical.byContradiction
    intro hn
    apply hne
    funext i
    cases he : m i
    · rfl
    · exact False.elim (hn ⟨i,he⟩)
  obtain ⟨i,hi⟩ := this
  have g := spectrum_drop h i
  have t := spectrum_add g (spectrum_clear g)
  suffices add (fun j => m (i+j)) (prepend false (shift (fun j => m (i+j)))) = pulse by
    rw [← this]; exact t
  funext n
  cases n <;> simp [add,shift,prepend,pulse,zero,hi]

end ClockSpectra
