import ClockSpectra.BinaryErase

/-! Uniform even tables, closed pairs and non-short mixed tables. -/
namespace ClockSpectra.Binary
variable {α : Type} {P : Table α} {A B : α}

theorem pulse_word {w : List α} (hw : Realizes P w pulse) : w ≠ [] := by
  intro he
  have hh : parity w = true := hw.2 []
  rw [he,parity_nil] at hh
  contradiction

theorem pairs (P : Table α) (h : ∀ i, (P i).length = 2) (A : α) :
    Realizes P (P A) zero := by
  have aux (w : List α) (hw : w.length = 2) (xs : List Bool) :
      (run P w xs).length = 2 := by
    induction xs generalizing w with
    | nil => exact hw
    | cons x xs ih =>
      rw [run]
      apply ih
      rw [sweep_stripe]
      have hst : (stripe x w).length = 1 := by
        obtain ⟨h₀,h₁⟩ := stripe_lengths w
        cases x <;> omega
      obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp hst
      simp [hi,h]
  refine ⟨⟨2,fun xs => Nat.le_of_eq (aux _ (h A) xs)⟩,fun xs => ?_⟩
  simp [parity,aux _ (h A) xs,zero]

def unary (P : Table (Fin 1)) : Label := if (P 0).length = 0 ∨ (P 0).length = 2 then .II else .I

theorem unary_correct (P : Table (Fin 1)) : HasClass P (unary P) := by
  have c (i : Fin 1) : i = 0 := by omega
  unfold unary
  split
  next h =>
    refine classII ?_ (fun m hm => upper_one P 0 c m hm 0)
    rcases h with h|h
    · exact pulse_of_zero (erased (List.length_eq_zero_iff.mp h))
    · exact pulse_of_zero (pairs P (fun i => by rw [c i,h]) 0)
  next h =>
    by_cases ha : parity (P 0) = true
    · exact odd_only (by intro i; rw [c i,ha])
    apply classI
    rintro ⟨w,hw⟩
    have hn : ∀ i, 2 ≤ (P i).length := by
      intro i
      rw [c i]
      simp [parity] at ha
      omega
    obtain ⟨i,hi,_⟩ := terminal hn hw.1 (pulse_word hw)
    rw [c i] at hi
    exact h (.inr hi)

variable [DecidableEq α]

omit [DecidableEq α] in
theorem pair_of_sole (w : List α) (hl : w.length = 2) (hu : ∀ i ∈ w, i = A) :
    w = [A,A] := by
  exact (List.eq_replicate_of_mem hu).trans (by rw [hl]; rfl)

def evenClass (P : Table α) (A B : α) : Label :=
  if P A = [] ∨ P B = [] ∨ P A = [A,A] ∨ P B = [B,B] ∨
    ((P A).length = 2 ∧ (P B).length = 2) then .II else .I

theorem even_correct (c : ∀ i, i = A ∨ i = B) (ha : parity (P A) = false)
    (hb : parity (P B) = false) : HasClass P (evenClass P A B) := by
  have hall (i) : parity (P i) = false := by rcases c i with rfl|rfl; exact ha; exact hb
  unfold evenClass
  split
  next h =>
    refine classII ?_ (quiet hall)
    rcases h with h|h|h|h|⟨h,k⟩
    · exact pulse_of_zero (erased h)
    · exact pulse_of_zero (erased h)
    · exact pulse_of_zero (fixed_pair h)
    · exact pulse_of_zero (fixed_pair h)
    · exact pulse_of_zero (pairs P (fun i => by rcases c i with rfl|rfl; exact h; exact k) A)
  next h =>
    apply classI
    rintro ⟨w,hw⟩
    have hn (i) : 2 ≤ (P i).length := by
      have he : (P i).length ≠ 0 := by
        intro hz
        have := List.length_eq_zero_iff.mp hz
        rcases c i with rfl|rfl
        · exact h (.inl this)
        · exact h (.inr (.inl this))
      have hp := hall i
      simp [parity] at hp; omega
    obtain ⟨i,hi,hs⟩ := terminal hn hw.1 (pulse_word hw)
    apply h
    rcases c i with rfl|rfl
    · right; right
      by_cases he : B ∈ P i
      · exact .inr (.inr ⟨hi,hs B he⟩)
      · exact .inl (pair_of_sole _ hi (fun j hj => (c j).resolve_right (by
          intro e; exact he (e ▸ hj))))
    · right; right; right
      by_cases he : A ∈ P i
      · exact .inr ⟨hs A he,hi⟩
      · exact .inl (pair_of_sole _ hi (fun j hj => (c j).resolve_left (by
          intro e; exact he (e ▸ hj))))

theorem length_inc (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B)
    (P : Table α) (w : List α) :
    (w.flatMap P).length = w.count A * (P A).length + w.count B * (P B).length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rcases c i with rfl|rfl
    · simp only [List.flatMap_cons,List.length_append,List.count_cons_self,List.count_cons_of_ne ne,
        ih,Nat.add_mul,Nat.one_mul]; omega
    · simp only [List.flatMap_cons,List.length_append,List.count_cons_self,List.count_cons_of_ne ne.symm,
        ih,Nat.add_mul,Nat.one_mul]; omega

/-- A critical source cannot feed a closed critical sink. -/
theorem no_inflow (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B)
    (ha : 3 ≤ (P A).length) (hb : P B = [B,B]) (h : (P A).count A = 2) :
    ¬ Bounded P [A] := by
  rintro ⟨M,hM⟩
  have growth (k : Nat) (w : List α) (hw : ∀ xs, (run P w xs).length ≤ M) :
      2*w.length + k*w.count A ≤ 2*M := by
    induction k generalizing w with
    | zero => simpa using Nat.mul_le_mul_left 2 (show w.length ≤ M from hw [])
    | succ k ih =>
      have h₀ := ih (sweep P false w) (fun xs => hw (false :: xs))
      have h₁ := ih (sweep P true w) (fun xs => hw (true :: xs))
      have hl := split_len P w
      rw [length_inc ne c,hb,List.length_cons,List.length_cons,List.length_nil] at hl
      have hc := clock_count ne c P w A
      simp [hb,h,List.count_cons_of_ne ne.symm] at hc
      have hn := congrArg (fun x : Nat => k*x) hc
      simp only [Nat.mul_add] at hn
      rw [Nat.succ_mul k,decompose ne c w]
      have := Nat.mul_le_mul_left (w.count A) ha
      rw [← Nat.mul_assoc] at hn
      omega
  have := growth (2*M+1) [A] hM
  simp at this
  omega

theorem closed_even (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B)
    (ha : parity (P A) = true) (hb : P B = [B,B]) :
    HasClass P (if (P A).count A = 0 then .III else .II) := by
  have hB := fixed_pair hb
  split
  next h =>
    apply classIII c
    refine realizes_iff.mpr ⟨ha,fun x => ?_⟩
    have aux (w : List α) (hw : A ∉ w) (x : Bool) : Realizes P (sweep P x w) zero := by
      induction w generalizing x with
      | nil => exact realizes_nil _
      | cons i w ih =>
        simp only [List.mem_cons,not_or] at hw
        have hi := (c i).resolve_left (Ne.symm hw.1)
        rw [hi]
        cases x with
        | true => exact ih hw.2 false
        | false =>
          have hz := realizes_add hB (ih hw.2 true)
          rw [show add zero zero = zero from rfl] at hz
          exact hz
    exact aux _ (List.count_eq_zero.mp h) _
  next h =>
    apply classII (pulse_of_zero hB)
    intro m hm
    apply Bool.eq_false_iff.mpr
    intro ht
    have he : parity (P B) = false := by simp [hb]
    obtain ⟨hi,hu⟩ := first_nonzero ne c ha he hm ht
    have h₂ := count_bound ne c hu (by simp)
    have he' := List.count_le_length (a := A) (l := P A)
    simp [parity] at ha
    exact no_inflow ne c (by omega) hb (by omega) hu

end ClockSpectra.Binary
