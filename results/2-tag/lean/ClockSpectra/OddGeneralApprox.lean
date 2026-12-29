import ClockSpectra.OddGeneralTree

/-!
# Explicit approximation from an odd identity

Suppose an identity r contains an odd number of copies of the distinguished
token A. Start with the empty product u. Replace all occurrences of A
in r by u and append the result to u. Each iterate omits A, and the
iterates eventually agree with A at every prescribed finite depth.
-/
namespace ClockSpectra.OddGeneral
variable {α : Type} {P : Table α} {n : Nat}

def bit (P : Table α) (u : List α) := flipAt P (u.flatMap P)

def Agree (P : Table α) (n : Nat) (u v : List α) :=
  ∀ p : Bits, p.length < n → bit P u p = bit P v p

theorem bit_join (P : Table α) (u v : List α) (p : Bits) :
    bit P (u++v) p = (bit P u p ^^ bit P v (feed P (u.flatMap P) p)) := by
  simp only [bit,flipAt,List.flatMap_append,run_append,parity_append]

theorem feed_comp (P : Table α) (u v : List α) (p : Bits) :
    feed P (u ++ v) p = feed P v (feed P u p) := by
  induction p generalizing u v with
  | nil => rfl
  | cons x p ih => simp only [feed,parity_append,sweep_append,ih,Bool.xor_assoc]

theorem feed_empty (P : Table α) (p : Bits) : feed P [] p = p := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [feed,sweep,ih]

theorem Agree.feed_eq {u v : List α} (h : Agree P n u v) (p : Bits) (hp : p.length ≤ n) :
    feed P (u.flatMap P) p = feed P (v.flatMap P) p := by
  suffices aux : ∀ q : Bits, q.reverse.length ≤ n →
      feed P (u.flatMap P) q.reverse = feed P (v.flatMap P) q.reverse by
    simpa using aux p.reverse (by simpa using hp)
  clear p hp
  intro q
  induction q with
  | nil => intro; rfl
  | cons b q ih =>
    rw [List.reverse_cons]
    intro hp
    simp only [List.length_append,List.length_cons,List.length_nil] at hp
    have he : flipAt P (u.flatMap P) q.reverse = flipAt P (v.flatMap P) q.reverse := h q.reverse hp
    rw [feed_last,feed_last,he,ih (by omega)]

theorem Agree.join {u v w z : List α} (h : Agree P n u v) (g : Agree P n w z) :
    Agree P n (u++w) (v++z) := by
  intro p hp
  rw [bit_join,bit_join,h p hp,h.feed_eq p (Nat.le_of_lt hp),g _ (by simpa using hp)]

theorem Agree.refl (P : Table α) (n : Nat) (u : List α) : Agree P n u u :=
  fun _ _ => rfl

theorem Agree.step {u v : List α} (h : Agree P (n+1) u v) (x : Bool) :
    Agree P n (stripe x (u.flatMap P)) (stripe x (v.flatMap P)) := by
  intro p hp
  have he := h (x::p) (by simpa)
  simpa only [bit,flipAt,run,sweep_stripe] using he

theorem combine_shift (P : Table α) (f : Bits → Bool) (p : Bits)
    (u : List α) (us : List (List α)) :
    combine P f p (us.map (u++·)) = combine P f (feed P u p) us := by
  induction us with
  | nil => rfl
  | cons w ws ih => rw [List.map_cons,combine,feed_comp,ih,combine]

variable [DecidableEq α] {A : α}

def sub (A : α) (u w : List α) := w.flatMap (fun a => if a = A then u else [a])

theorem sub_omit {u : List α} (hu : A ∉ u) (w : List α) : A ∉ sub A u w := by
  intro h
  obtain ⟨i,hi,hj⟩ := List.mem_flatMap.mp h
  by_cases he : i = A
  · exact hu (by simpa [he] using hj)
  · simp [he,Ne.symm he] at hj

theorem sub_agree {u : List α} (h : Agree P n [A] u) (w : List α) :
    Agree P n w (sub A u w) := by
  induction w with
  | nil => exact Agree.refl P n []
  | cons i w ih =>
    change Agree P n ([i]++w) ((if i = A then u else [i]) ++ sub A u w)
    by_cases hi : i = A
    · rw [hi,ite_eq_left rfl]; exact h.join ih
    · rw [ite_eq_right hi]; exact (Agree.refl P n [i]).join ih

def before (P : Table α) (A : α) : List α → List (List α)
  | [] => []
  | i::w => let q := (before P A w).map (P i ++ ·)
            if i = A then []::q else q

theorem count_before (P : Table α) (A : α) (w : List α) :
    (before P A w).length = w.count A := by
  induction w with
  | nil => simp [before]
  | cons i w ih =>
    by_cases hi : i = A <;> simp [before,hi,ih]

def delta (P : Table α) (A : α) (u : List α) (p : Bits) := bit P [A] p ^^ bit P u p

theorem combine_sub {u : List α} (h : Agree P n [A] u) (w : List α) (p : Bits)
    (hp : p.length = n) :
    (bit P w p ^^ bit P (sub A u w) p) = combine P (delta P A u) p (before P A w) := by
  induction w generalizing p with
  | nil => simp [sub,combine,before]
  | cons i w ih =>
    change (bit P ([i] ++ w) p ^^ bit P ((if i = A then u else [i]) ++ sub A u w) p) = _
    have hi : Agree P n [i] (if i = A then u else [i]) := by
      split
      next e => subst i;exact h
      next => exact Agree.refl P n [i]
    rw [bit_join,bit_join,← hi.feed_eq p (by omega)]
    rw [(by decide : ∀ a b c d : Bool,
      ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d))) _ _ _ _]
    rw [ih _ (by simpa using hp)]
    by_cases e : i = A
    · subst i
      simp only [before,↓reduceIte,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        combine,feed_empty,combine_shift,delta]
    · simp only [before,e,↓reduceIte,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        Bool.xor_self,Bool.false_xor,combine_shift]

def iterate (A : α) (w : List α) : Nat → List α
  | 0 => []
  | i+1 => let u := iterate A w i
           u ++ sub A u w

theorem iter_omit (A : α) (w : List α) (i : Nat) : A ∉ iterate A w i := by
  induction i with
  | zero => simp [iterate]
  | succ i ih => simp only [iterate,List.mem_append,not_or]; exact ⟨ih,sub_omit ih w⟩

theorem improve {w u : List α} (hw : Realizes P (w.flatMap P) zero)
    (h : Agree P n [A] u) (p : Bits) (hp : p.length = n) :
    delta P A (u ++ sub A u w) p =
      combine P (delta P A u) p ([] :: (before P A w).map ([A].flatMap P ++ ·)) := by
  have eq := combine_sub h w (feed P ([A].flatMap P) p) (by simpa using hp)
  have hz (q) : bit P w q = false := hw.2 q
  rw [hz,Bool.false_xor] at eq
  rw [combine,feed_empty,combine_shift,←eq,h.feed_eq p (by omega)]
  simp only [delta,bit_join,Bool.xor_assoc]

theorem iterate_agrees {w : List α} (hw : Realizes P (w.flatMap P) zero)
    (ho : w.count A % 2 = 1) (d : Nat) :
    ∃ s, ∀ i, s ≤ i → Agree P d [A] (iterate A w i) := by
  induction d with
  | zero => exact ⟨0,fun _ _ _ h => by omega⟩
  | succ d ih =>
    obtain ⟨s,hs⟩ := ih
    let us := [] :: (before P A w).map ([A].flatMap P ++ ·)
    have hpar : parity us = false := by
      rw [parity_cons]
      simp [parity,count_before,ho]
    obtain ⟨t,ht,hf⟩ := nilpotent (P := P) hpar d
      (fun i => delta P A (iterate A w i)) s (fun i hi p hp => improve hw (hs i hi) p hp)
    refine ⟨t,fun i hi p hp => ?_⟩
    by_cases e : p.length = d
    · exact (xor_zero ..).mp (hf i hi p e)
    · exact hs i (by omega) _ (by omega)

end ClockSpectra.OddGeneral
