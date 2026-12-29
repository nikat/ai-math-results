import ClockSpectra.Model

/-!
# Nilpotence of an even sum of prefix substitutions

The substitutions send a sibling pair to another sibling pair, allowing
exchange of the two siblings. An even sum annihilates functions on level
zero. On the next level iterate the sum until the sibling difference
vanishes, then apply the induction hypothesis on the quotient level.
-/
namespace ClockSpectra.OddGeneral
abbrev Bits := List Bool
variable {α : Type} {P : Table α}

def flipAt (P : Table α) (u : List α) (p : Bits) := parity (run P u p)

theorem feed_last (P : Table α) (u : List α) (p : Bits) (b : Bool) :
    feed P u (p ++ [b]) = feed P u p ++ [b ^^ flipAt P u p] := by
  induction p generalizing u with
  | nil => rfl
  | cons x p ih =>
    simp only [List.cons_append,feed,ih,flipAt,run]

def combine (P : Table α) (f : Bits → Bool) (p : Bits) : List (List α) → Bool
  | [] => false
  | u :: us => f (feed P u p) ^^ combine P f p us

def diff (f : Bits → Bool) (p : Bits) := f (p ++ [false]) ^^ f (p ++ [true])

theorem combine_zero (P : Table α) (f : Bits → Bool) (us : List (List α)) :
    combine P f [] us = (parity us && f []) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [combine,ih,parity_cons,feed]
    cases parity us <;> cases f [] <;> rfl

theorem combine_diff (P : Table α) (f : Bits → Bool) (p : Bits) (us : List (List α)) :
    combine P (diff f) p us =
      (combine P f (p ++ [false]) us ^^ combine P f (p ++ [true]) us) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [combine,diff,ih,feed_last]
    cases flipAt P u p <;> simp only [Bool.false_xor,Bool.true_xor,Bool.not_true,
      Bool.not_false]
    · exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
        ((a ^^ c) ^^ (b ^^ d))) _ _ _ _
    · exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
        ((b ^^ c) ^^ (a ^^ d))) _ _ _ _

theorem xor_zero : ∀ a b : Bool, (a ^^ b) = false ↔ a = b := by decide

theorem combine_flat (P : Table α) (f : Bits → Bool) (p : Bits) (us : List (List α))
    (hf : ∀ q : Bits, q.length = p.length → diff f q = false) :
    combine P (fun q => f (q ++ [false])) p us = combine P f (p ++ [false]) us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [combine,combine,ih,feed_last,Bool.false_xor]
    have h := hf (feed P u p) (feed_length ..)
    cases flipAt P u p
    · rfl
    · simp only [diff,xor_zero] at h
      rw [h]

theorem nilpotent {us : List (List α)} (he : parity us = false) (n : Nat)
    (F : Nat → Bits → Bool) (s : Nat)
    (step : ∀ i, s ≤ i → ∀ p : Bits, p.length = n →
      F (i+1) p = combine P (F i) p us) :
    ∃ t, s ≤ t ∧ ∀ i, t ≤ i → ∀ p : Bits, p.length = n → F i p = false := by
  induction n generalizing F s with
  | zero =>
    refine ⟨s+1,by omega,?_⟩
    intro i hi p hp
    have := List.eq_nil_of_length_eq_zero hp
    subst p
    cases i with
    | zero => omega
    | succ i => rw [step i (by omega) [] rfl,combine_zero,he,Bool.false_and]
  | succ n ih =>
    have ds (i) (hi : s ≤ i) (p : Bits) (hp : p.length = n) :
        diff (F (i+1)) p = combine P (diff (F i)) p us := by
      rw [combine_diff,diff,step i hi _ (by simp [hp]),step i hi _ (by simp [hp])]
    obtain ⟨t,ht,hd⟩ := ih (fun i => diff (F i)) s ds
    have fs (i) (hi : t ≤ i) (p : Bits) (hp : p.length = n) :
        F (i+1) (p ++ [false]) = combine P (fun q => F i (q ++ [false])) p us := by
      rw [step i (by omega) _ (by simp [hp])]
      exact (combine_flat _ _ _ _ (fun q hq => hd i hi q (hq.trans hp))).symm
    obtain ⟨r,hr,hf⟩ := ih (fun i p => F i (p ++ [false])) t fs
    refine ⟨r,by omega,?_⟩
    intro i hi p hp
    obtain ⟨q,b,rfl⟩ : ∃ q b, p = q ++ [b] := by
      cases e : p.reverse with
      | nil => have := congrArg List.length e; simp [hp] at this
      | cons b q => exact ⟨q.reverse,b,by simpa using congrArg List.reverse e⟩
    have hq : q.length = n := by simpa using hp
    have eq := hd i (by omega) q hq
    simp only [diff,xor_zero] at eq
    cases b
    · exact hf i hi q hq
    · rw [←eq]; exact hf i hi q hq

end ClockSpectra.OddGeneral
