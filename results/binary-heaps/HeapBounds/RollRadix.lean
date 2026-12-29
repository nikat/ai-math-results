import HeapBounds.RollPanel
import HeapBounds.SmallPacked

/-! Pack both marginal ages in a single positive integer. The first
uses adjacent digits, the second every ninth digit. One multiplication
therefore gives all 81 pair products with no collisions. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


namespace Wide
def digits (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f 0 + b * digits b (fun i => f (i+1)) n

theorem get (b : ℕ) (f : ℕ → ℕ) {i n : ℕ} (hi : i < n)
    (h : ∀ j, j < n → f j < b) :
    digits b f n / b^i % b = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have hf := h 0 (Nat.zero_lt_succ _)
    have hp := Nat.zero_lt_of_lt hf
    rw [digits]
    cases i with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hf]
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hf,
        zero_add]
      exact ih _ (by omega) (fun j hj => h (j+1) (by omega))

theorem linear (b n k : ℕ) (f g : ℕ → ℕ) :
    digits b (fun i => k*f i + g i) n = k*digits b f n + digits b g n := by
  induction n generalizing f g with
  | zero => simp [digits]
  | succ n ih =>
    simp only [digits]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem factor (b n k : ℕ) (f : ℕ → ℕ) :
    digits b (fun i => f i * k) n = digits b f n * k := by
  induction n generalizing f with
  | zero => simp [digits]
  | succ n ih =>
    simp only [digits]
    rw [ih (fun i => f (i+1))]
    ring

theorem append (b n m : ℕ) (f : ℕ → ℕ) :
    digits b f (n+m) = digits b f n + b^n * digits b (fun i => f (i+n)) m := by
  induction n generalizing f with
  | zero => simp [digits]
  | succ n ih =>
    rw [Nat.succ_add,digits,digits,ih]
    simp only [pow_succ,Nat.add_assoc]
    ring

def pair (f g : ℕ → ℕ) (i : ℕ) := f (i%9) * g (i/9)

theorem cells (b n : ℕ) (f g : ℕ → ℕ) :
    digits b f 9 * digits (b^9) g n = digits b (pair f g) (9*n) := by
  induction n generalizing g with
  | zero => simp [digits]
  | succ n ih =>
    have e : (fun i => pair f g (i+9)) = pair f (fun i => g (i+1)) := by
      funext i
      unfold pair
      congr 2 <;> omega
    have first : digits b (pair f g) 9 = digits b (fun i => f i*g 0) 9 := by
      norm_num [digits,pair]
    rw [show digits (b^9) g (n+1) = g 0 + b^9*digits (b^9) (fun i => g (i+1)) n from rfl,
      Nat.mul_succ,Nat.add_comm (9*n),append b 9 (9*n),first,factor,e,
      ← ih (fun i => g (i+1))]
    ring
end Wide

end
end HeapBounds.Truncation.Concrete.Count.Roll

