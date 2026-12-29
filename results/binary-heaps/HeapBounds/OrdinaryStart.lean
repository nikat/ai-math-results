import HeapBounds.OrdinaryMoments
import HeapBounds.HighExact
import HeapBounds.CloseTwin

/-! Normalize the guarded price at zero low visits using the three
ordinary start prices. This avoids a separate initial guard table. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Plain
open Boundary
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

def common : ℤ := 1632419932500
def offsetNum : ℤ := 7331516946418
def start : ℕ → ℤ
  | 0 => 10551218653618
  | 1 => 25736517779197
  | _ => 35531451911197

theorem offset_eq : (offsetNum:ℝ) = common * offset := by norm_num [offset,offsetNum,common]

theorem start_eq (k : ℕ) (hk : k ≤ 2) :
    (start k:ℝ) = common * (plainCost law63 (tail k 0) + offset) := by
  have split : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases split with rfl|rfl|rfl
  · change _ = (common:ℝ) * (plainCost law63 [] + offset)
    rw [Closing.ordinary_empty]
    norm_num [start,common,offset]
  · change _ = (common:ℝ) * (plainCost law63 [.H] + offset)
    rw [High.price_1]
    norm_num [start,common,offset]
  · change _ = (common:ℝ) * (plainCost law63 [.H,.H] + offset)
    rw [High.price_2]
    norm_num [start,common,offset]

def units (d : ℤ) (n : ℕ) := scale n * (2*d*d)

def both (v : Table) (k n : ℕ) :=
  2*direct (selectedTable v) k n true 0 0 + 311*direct (basicTable v) k n false 0 0

theorem join_eq (k n : ℕ) :
    315 * (plainCost law63 (tail k n) + offset) =
      2*alt pair k n + 2*run k n (switch marked) + 311*run k n basic := by
  rw [identity]
  change 315 * ((2*alt pair k n + 2*run k n (switch marked) + 311*run k n basic)/315) = _
  ring

variable {v : Table} {d : ℤ}

theorem Valid.both_eq (h : Valid v d) (k n : ℕ) (hk : k ≤ 2) (hn : n ≤ 8) :
    (both v k n:ℝ) = units d n *
      (2*run k n (switch marked) + 311*run k n basic) := by
  have u : 0+n ≤ 8 := by omega
  have e := direct_eq k hk n h.selected.swap u u
  have f := direct_eq k hk n h.residual u u
  rw [h.selectedDen] at e
  rw [h.basicDen] at f
  unfold both units
  push_cast
  change (direct (selectedTable v) k n true 0 0 : ℝ) = _ at e
  rw [e,f]
  ring

def seed (v : Table) (d : ℤ) (k : ℕ) :=
  315*start k*units d 0 - common*both v k 0

def base (d : ℤ) := 2*common*units d 0

theorem Valid.seed_eq (h : Valid v d) (k : ℕ) (hk : k ≤ 2) :
    (seed v d k:ℝ) = base d * alt pair k 0 := by
  unfold seed base
  push_cast
  rw [h.both_eq k 0 hk (by decide),start_eq k hk]
  have e : plainCost law63 (tail k 0) + offset =
      (2*alt pair k 0 + 2*run k 0 (switch marked) + 311*run k 0 basic)/315 := by
    linarith only [join_eq k 0]
  rw [e]
  ring

def denom (d : ℤ) (n : ℕ) := 315*61*base d*units d n*common
def num (v : Table) (d : ℤ) (k n : ℕ) :=
  (2*guarded (seed v d) (base d) (selectedTable v) k n +
    61*base d*both v k n)*common - 315*61*base d*units d n*offsetNum

theorem Valid.value_eq (h : Valid v d) (k n : ℕ) (hk : k ≤ 2) (hn : n ≤ 8) :
    (num v d k n : ℝ) = denom d n * plainCost law63 (tail k n) := by
  have g := guard_general pair (seed v d) (base d) h.selected k hk n (h.seed_eq k hk) hn
  rw [h.selectedDen] at g
  have e : plainCost law63 (tail k n) =
      (2*alt pair k n + 2*run k n (switch marked) + 311*run k n basic)/315 - offset := by
    linarith only [join_eq k n]
  unfold num denom
  push_cast
  rw [g,h.both_eq k n hk hn,offset_eq,e]
  unfold units
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Count.Serial.Plain

#print axioms HeapBounds.Truncation.Concrete.Count.Serial.Plain.Valid.value_eq
