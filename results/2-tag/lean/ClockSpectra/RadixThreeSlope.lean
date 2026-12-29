import ClockSpectra.RadixThreeCore

/-!
For the other split pattern the linear part of the source exchanges the
two quadrants in which the coordinates have opposite signs. Each source
strictly increases the magnitude of the first coordinate in those
quadrants. The lower tokens are positive translations.
-/
namespace ClockSpectra.RadixThree
open Profile Pump Stationary

def expanding : Triple := ([0,0,1],[2],[1,1])

def affine : Model
  | 0,p => (2*p.2-p.1-1,p.1-p.2-1)
  | 1,p => (p.1+1,p.2)
  | 2,p => (p.1,p.2+1)

theorem affine_valid : Valid (table expanding) affine := by
  intro i x p
  match i with
  | 0 | 1 | 2 => cases x <;>
      simp [affine,table,expanding,digit,play,stripe] <;> omega

def Far (p q : Point) (n : Nat) : Prop :=
  (q.1 < p.1 ∧ p.2 < q.2 ∧ (n : Int) ≤ p.1-q.1) ∨
  (p.1 < q.1 ∧ q.2 < p.2 ∧ (n : Int) ≤ q.1-p.1)

theorem far_word (w : W) (p q : Point) (n : Nat) (h : Far p q n) :
    Far (play affine w p) (play affine w q) (n + w.count 0) := by
  induction w generalizing p q n with
  | nil => exact h
  | cons i w ih =>
    have hs : Far (affine i p) (affine i q) (n + [i].count 0) := by
      match i with
      | 0 | 1 | 2 => simp [Far,affine] at * <;> omega
    have he : n + (i::w).count 0 = n + [i].count 0 + w.count 0 := by
      rw [List.count_cons,List.count_cons,List.count_nil]
      omega
    rw [play,play,he]
    exact ih _ _ _ hs

theorem lower_word (w : W) (p : Point) (h : w.count 0 = 0) :
    (play affine w p).1 + (play affine w p).2 = p.1 + p.2 + (w.length : Int) := by
  induction w generalizing p with
  | nil => simp [play]
  | cons i w ih =>
    rw [List.count_cons] at h
    rw [play,ih _ (by omega)]
    match i with
    | 0 | 1 | 2 => simp [affine] at h ⊢ <;> omega

theorem expanding_class : HasClass (table expanding) .I := by
  apply Binary.classI
  intro hp
  obtain ⟨n,_,w,hl,hw⟩ := (pulse_iff_consecutive _).mp hp
  have he := far_word w (1,0) (0,1) 1 (by unfold Far; omega)
  rw [affine_valid.id hw,affine_valid.id hw] at he
  have hz : w.count 0 = 0 := by simp [Far] at he; omega
  have ht := lower_word w (0,0) hz
  rw [affine_valid.id hw] at ht
  omega

end ClockSpectra.RadixThree
