import ClockSpectra.TraceSplitWords

/-!
# The exact identity equation in the split case

At every section the score discrepancy is halved. Conversely, if
the discrepancy vanishes then every section is even. The total number
of the two source symbols is preserved, giving a uniform length bound.
-/
namespace ClockSpectra.Trace.SplitDouble

variable {P : Rules} {w : Word}

def U (P : Rules) := extraA P + 2*extraB P
def V (P : Rules) := 2*extraA P + extraB P
def score (P : Rules) (w : Word) := U P*w.count 0 + V P*w.count 1
def size (w : Word) := w.count 0 + w.count 1

theorem Pattern.equation (h : Pattern P) (w : Word) (x : Bool) :
    2*score P (child P w x) + 3*w.length = score P w + 3*(w.flatMap P).length := by
  unfold score U V
  rw [(h.children w x).1,(h.children w x).2,h.expansion]
  grind only

theorem Pattern.value (h : Pattern P) (hw : Realizes P (w.flatMap P) zero) :
    score P w = 3*w.length := by
  have all (n : Nat) : ∀ u, Realizes P (u.flatMap P) zero →
      (2 : Int)^n ∣ (score P u : Int) - 3*u.length := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro u hu
      have hf := ih _ (step hu false)
      have he := h.equation u false
      have hg := h.even hu
      rw [Int.pow_succ,Int.mul_comm]
      rw [show (score P u : Int)-3*u.length =
        2*((score P (child P u false) : Int)-3*(child P u false).length) by omega]
      exact Int.mul_dvd_mul_left _ hf
  let N := ((score P w : Int) - 3*w.length).natAbs
  have ht := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (all N w hw)
    (by rw [Int.natAbs_pow]; exact Nat.lt_two_pow_self)
  omega

theorem Pattern.identity (h : Pattern P) (he : score P w = 3*w.length) :
    Realizes P (w.flatMap P) zero := by
  have all (u : Word) (hf : score P u = 3*u.length) (xs : List Bool) :
      (run P (u.flatMap P) xs).length ≤ 2*((U P + V P)*size u) ∧
      parity (run P (u.flatMap P) xs) = false := by
    induction xs generalizing u with
    | nil =>
      have hg := h.equation u false
      have hk : score P (child P u false) ≤ (U P+V P)*size u := by
        unfold score size
        rw [Nat.add_mul,(h.children u false).1,(h.children u false).2]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
          (Nat.mul_le_mul_left _ (by omega))
      change (u.flatMap P).length ≤ 2*((U P + V P)*size u) ∧ parity (u.flatMap P) = false
      simp [parity,-List.length_flatMap]
      omega
    | cons x xs ih =>
      have hg := h.equation u x
      have hs : size (child P u x) = size u := by
        unfold size
        rw [(h.children u x).1,(h.children u x).2,Nat.add_comm]
      have ht := stripe_lengths (u.flatMap P)
      have hn : score P (child P u x) = 3*(child P u x).length := by
        change _ = 3*(stripe x (u.flatMap P)).length
        cases x <;> omega
      have hh := ih _ hn
      rw [hs] at hh
      rw [run,sweep_stripe]
      exact hh
  exact ⟨⟨_,fun xs => (all _ he xs).1⟩,fun xs => (all _ he xs).2⟩

theorem Pattern.identity_iff (h : Pattern P) (w : Word) :
    Realizes P (w.flatMap P) zero ↔
      U P*w.count 0 + V P*w.count 1 = 3*w.length :=
  ⟨h.value,h.identity⟩

end ClockSpectra.Trace.SplitDouble
