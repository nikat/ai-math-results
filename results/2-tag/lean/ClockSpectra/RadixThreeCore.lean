import ClockSpectra.StationaryCore

/-!
An integer model for interleaved binary digits. The first component
contains the even digits and the second contains the odd digits, both
with the bits complemented. An identity of production tokens therefore
acts identically on every pair of integers.
-/
namespace ClockSpectra.RadixThree
open Profile Pump Stationary
abbrev Point := Int × Int
abbrev Model := Letter → Point → Point

def digit (x : Bool) (p : Point) : Point := (((!x).toNat : Int) + 2*p.2,p.1)
def play (f : Model) : W → Point → Point
  | [], p => p
  | i::w, p => play f w (f i p)

def Valid (P : Rules) (f : Model) : Prop :=
  ∀ i x p, f i (digit x p) = digit (x ^^ parity (P i)) (play f (stripe x (P i)) p)

variable {P : Rules} {f : Model}

theorem play_append (f : Model) (u v : W) (p : Point) :
    play f (u ++ v) p = play f v (play f u p) := by
  induction u generalizing p with
  | nil => rfl
  | cons i u ih => simp [play,ih]

theorem Valid.expand (h : Valid P f) (w : W) (x : Bool) (p : Point) :
    play f w (digit x p) =
      digit (x ^^ parity (w.flatMap P)) (play f (child P x w) p) := by
  unfold Stationary.child
  induction w generalizing x p with
  | nil => simp [stripe,play]
  | cons i w ih =>
    rw [play,h,ih,List.flatMap_cons,parity_append,Stationary.stripe_append,
      play_append,Bool.xor_assoc]

theorem decompose (p : Point) : ∃ x q, p = digit x q := by
  obtain ⟨a,b⟩ := p
  by_cases e : a % 2 = 0
  · exact ⟨true,(b,a/2),by simp [digit]; omega⟩
  · exact ⟨false,(b,a/2),by simp [digit]; omega⟩

theorem Valid.id {w : W} (h : Valid P f) (hw : IdWord P w) (p : Point) :
    play f w p = p := by
  have step (u : W) (hu : IdWord P u) (x q) :
      play f u (digit x q) = digit x (play f (child P x u) q) := by
    rw [h.expand,show parity (u.flatMap P) = false from hu.2 [],Bool.xor_false]
  have every (n : Nat) : ∀ u, IdWord P u → ∀ p,
      (2 : Int)^n ∣ (play f u p).1 - p.1 ∧ (2 : Int)^n ∣ (play f u p).2 - p.2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have first (u : W) (hu : IdWord P u) (p : Point) :
          (2 : Int)^(n+1) ∣ (play f u p).1 - p.1 := by
        obtain ⟨x,q,rfl⟩ := decompose p
        rw [step u hu]
        simp only [digit]
        rw [show (((!x).toNat : Int) + 2*(play f (child P x u) q).2) -
          (((!x).toNat : Int) + 2*q.2) = 2*((play f (child P x u) q).2-q.2) by omega,
          Int.pow_succ,Int.mul_comm]
        exact Int.mul_dvd_mul_left _ (ih _ (child_id hu x) q).2
      intro u hu p
      refine ⟨first u hu p,?_⟩
      obtain ⟨x,q,rfl⟩ := decompose p
      rw [step u hu]
      exact first _ (child_id hu x) q
  have eq (x y : Int) (he : ∀ n : Nat, (2 : Int)^n ∣ x-y) : x = y := by
    have hz : x-y = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (he (x-y).natAbs)
      rw [Int.natAbs_pow]
      exact Nat.lt_two_pow_self
    omega
  exact Prod.ext (eq _ _ (fun n => (every n _ hw p).1))
    (eq _ _ (fun n => (every n _ hw p).2))

end ClockSpectra.RadixThree
