import HeapBounds.RollSettled
import HeapBounds.FirstRecord
import HeapBounds.MomentTests

/-! Recover terminal prices from the fee, the next two high
observations and the correction on deferred returns. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll.Recover
open Serial.Hist (Group rows eval)
open Serial (Tag advance)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
set_option Elab.async false

def Start := ∀ (g : Group) (z : Tag),
  (First.value0 g z : ℝ) = eval (Serial.value z) (rows g)

theorem no_correction (x : S31) : correction 0 x = 0 := by
  have a (s : S31) : after 0 s = Serial.read 0 s := by
    simp only [after,Serial.endPay,Serial.gap,ite_true]
    ring
  have b (z : S31 ⊕ P31) : changeAt 0 z = 0 := by
    rw [changeAt,funext a]
    cases z with
    | inl t =>
      change after 0 t - (0 + Serial.read 0 t) = 0
      rw [a,zero_add,sub_self]
    | inr p =>
      change (0:ℕ) + (thirtyOne.clear true p).price (Serial.read 0) -
        (thirtyOne.clear true p).price (Serial.read 0) = 0
      simp
  rw [correction,funext b,Dist.const]

theorem constant (c : ℝ) (m : ℕ) (s : S31) : advance (fun _ => c) m s = c := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simp only [advance,funext ih,Dist.const]

theorem last_zero (m : ℕ) (x : S31) :
    advance (Serial.terminal 0) m x =
      advance Serial.fee m x + advance (Serial.read 0) (m+1) x := by
  rw [advance_terminal,funext no_correction,constant,Serial.gap,ite_eq_left rfl]
  ring

theorem linear (f g : S31 → ℝ) (a b : ℝ) (t : Serial.Hist.Rows) :
    eval (fun x => a*f x+b*g x) t = a*eval f t+b*eval g t := by
  induction t with
  | nil => simp [eval]
  | cons h t ih =>
    obtain ⟨x,k⟩ := h
    rw [eval,eval,eval,ih]
    ring

theorem addition (f g : S31 → ℝ) (t : Serial.Hist.Rows) :
    eval (fun x => f x + g x) t = eval f t + eval g t := by
  simpa using linear f g 1 1 t

theorem terminal (k i : ℕ) (t : Serial.Hist.Rows) :
    eval (advance (Serial.terminal k) i) t =
      eval (advance Serial.fee i) t + Serial.gap k * eval (fun _ => 1) t +
      (eval (advance (Serial.read 0) (i+1)) t + eval (advance (Serial.read k) (i+1)) t)/2 +
      eval (advance (correction k) i) t := by
  rw [funext (advance_terminal k i)]
  induction t with
  | nil => simp [eval]
  | cons h t ih =>
    obtain ⟨x,n⟩ := h
    simp only [eval,ih]
    ring

def later (v : Outcomes) (d : ℤ) (g : Group) (i : ℕ) : Tag → ℤ
  | .unit => 2*d*First.value0 g .unit
  | .fee => 2*v g .fee i
  | .reg => 2*v g .reg i
  | .h0 => 2*v g .h0 i
  | .h1 => 2*v g .h1 i
  | .h2 => 2*v g .h2 i
  | .t0 => 2*v g .fee i + 2*v g .h0 (i+1)
  | .t1 => 2*v g .fee i + 4*d*First.value0 g .unit +
      v g .h0 (i+1) + v g .h1 (i+1) + 2*v g .a1 i
  | .t2 => 2*v g .fee i + 6*d*First.value0 g .unit +
      v g .h0 (i+1) + v g .h2 (i+1) + 2*v g .a2 i

def tally (v : Outcomes) (d : ℤ) (g : Group) : ℕ → Tag → ℤ
  | 0,z => 2*d*First.value0 g z
  | i+1,z => later v d g i z

variable {v : Outcomes} {d : ℤ}

theorem later_eq (h : Settled v d) (b : Start) (g : Group) (i : ℕ) (hi : i+1 ≤ 8) (z : Tag) :
    (later v d g i z : ℝ) = 2*d*eval (advance (Serial.value z) (i+1)) (rows g) := by
  have u : (First.value0 g .unit:ℝ) = eval (fun _ => 1) (rows g) := b g .unit
  have s (a : Field) := h g a i (by omega)
  have t (a : Field) := h g a (i+1) hi
  cases z
  · simp only [later,Serial.value,funext (constant 1 (i+1))]
    push_cast
    rw [u]
  · simp only [later,Serial.value]
    push_cast
    rw [s .fee,observe]
    ring
  · simp only [later,Serial.value]
    push_cast
    rw [s .reg,observe]
    ring
  · simp only [later,Serial.value]
    push_cast
    rw [s .h0,observe]
    ring
  · simp only [later,Serial.value]
    push_cast
    rw [s .h1,observe]
    ring
  · simp only [later,Serial.value]
    push_cast
    rw [s .h2,observe]
    ring
  · simp only [later,Serial.value]
    push_cast
    rw [s .fee,t .h0,funext (last_zero (i+1)),addition]
    simp only [observe]
    ring
  · simp only [later,Serial.value]
    push_cast
    rw [s .fee,t .h0,t .h1,s .a1,terminal,u]
    simp only [observe,Serial.gap,one_ne_zero,ite_false,Nat.cast_one]
    ring
  · simp only [later,Serial.value]
    push_cast
    rw [s .fee,t .h0,t .h2,s .a2,terminal,u]
    norm_num [observe,Serial.gap]
    ring

theorem tally_eq (h : Settled v d) (b : Start) (g : Group) (i : ℕ) (hi : i ≤ 8) (z : Tag) :
    (tally v d g i z : ℝ) =
      2*d*Serial.Hist.size g * Serial.Hist.value g (advance (Serial.value z) i) := by
  rw [mul_assoc (2*(d:ℝ)),Serial.Hist.formula]
  cases i with
  | zero =>
    simp only [tally,advance]
    push_cast
    rw [b g z]
  | succ i => exact later_eq h b g i hi z

end
end HeapBounds.Truncation.Concrete.Count.Roll.Recover
