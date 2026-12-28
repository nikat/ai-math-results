import SerialTag32.LivePacket

/-! Uniform bounds for every prefix of a selection program. -/
namespace SerialTag32.Live
open Control Space

def Peak (B : Nat) : List Mask → Banks → Prop
  | [], bs => dataSize bs ≤ B
  | m::ms, bs => dataSize bs ≤ B ∧ Peak B ms (pulse m bs)

variable {B : Nat} {s t : List Mask} {bs : Banks}

theorem Peak.front (a : Peak B s bs) : dataSize bs ≤ B := by
  cases s with
  | nil => exact a
  | cons => exact a.1

theorem Peak.back (a : Peak B s bs) : dataSize (play s bs) ≤ B := by
  induction s generalizing bs with
  | nil => exact a
  | cons _ _ ih => exact ih a.2

theorem Peak.append (a : Peak B s bs) (b : Peak B t (play s bs)) : Peak B (s++t) bs := by
  induction s generalizing bs with
  | nil => exact b
  | cons _ _ ih => exact ⟨a.1,ih a.2 b⟩

theorem Peak.mono {A : Nat} (a : Peak A s bs) (le : A ≤ B) : Peak B s bs := by
  induction s generalizing bs with
  | nil => exact Nat.le_trans a.front le
  | cons _ _ ih => exact ⟨Nat.le_trans a.1 le,ih a.2⟩

theorem short {l : Nat} (h : s.length ≤ l) (e : 2^l * dataSize bs ≤ B) : Peak B s bs := by
  induction s generalizing l bs with
  | nil =>
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos l)) e
  | cons m ms ih =>
    rw [List.length_cons] at h
    refine ⟨Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos l)) e,?_⟩
    cases l with
    | zero => omega
    | succ l =>
      apply ih (l:=l) (by omega)
      rw [Nat.pow_succ,Nat.mul_assoc] at e
      exact Nat.le_trans (Nat.mul_le_mul_left _ (apply_size _ _ _ _)) e

theorem block (h : s.length ≤ 128) (cap : dataSize bs ≤ B) :
    Peak (2^128*B) s bs := short h (Nat.mul_le_mul_left _ cap)

end SerialTag32.Live
