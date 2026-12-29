import HeapBounds.ReflectStep

/-! Each additional level consumes a signed integer table, rescales it
for the new step denominator, and returns the two uncut child prices. -/
namespace HeapBounds.TermCheck.PrefixData.Reflect
open Truncation Routing.Fast Guard Guard.Letter Guard.Mark
noncomputable section

theorem adjust_dot {m k : ℕ} {x : I} (h : depth k x = true) (f : Price) :
    I.dot (den m) (adjust m k x) f = (den m:ℝ)^k * I.dot 1 x f := by
  induction x generalizing k f with
  | nil => simp [adjust,I.dot]
  | node n l r hl hr =>
    cases k with
    | zero =>
      cases l <;> cases r <;> simp_all [depth,adjust,I.dot]
    | succ k =>
      simp only [depth,Bool.and_eq_true] at h
      rw [adjust,I.dot,I.dot]
      simp only [Nat.add_sub_cancel,hl h.1,hr h.2]
      push_cast
      ring

def tune (m : ℕ) (r : Rule) (f : Price) : Price :=
  match r with
  | .plain => f
  | .fair => fun w => (f w + f (L::w))/2
  | .vacant => fun w => f w / 2 + ((m:ℝ) * f (L::w) - f (H::w))/(2*((m:ℝ)-1))

theorem distribute_dot {m : ℕ} (hm : 1 < m) (r : Rule) (x : I) (f : Price) :
    I.dot 1 (distribute m r x) f = unit m * I.dot 1 x (tune m r f) := by
  have pos : (1:ℝ) < m := by exact_mod_cast hm
  have ne : (m:ℝ)-1 ≠ 0 := by linarith
  have h : tune m .vacant f =
      fun w => (1/2:ℝ)*f w + ((m:ℝ)/(2*((m:ℝ)-1))*f (L::w) +
        (-1/(2*((m:ℝ)-1)))*f (H::w)) := by
    funext w
    simp only [tune]
    ring
  have e : tune m .fair f = fun w => (1/2:ℝ)*(f w + f (L::w)) := by
    funext w
    simp only [tune]
    ring
  cases r with
  | plain => simp [tune,distribute]
  | fair =>
    rw [e]
    simp only [distribute,I.dot_add,I.dot_mul,I.dot_before,I.dot_mul_f,I.dot_add_f,unit]
    push_cast
    ring
  | vacant =>
    rw [h]
    simp only [distribute,I.dot_add,I.dot_mul,I.dot_before,I.dot_mul_f,I.dot_add_f,unit]
    push_cast
    field_simp

def high (i : Bool) (f : Price) : Price := cond i (fun w => f (H::w)) f

def next (m : ℕ) (t : Mark) (hi : Bool) (r : Rule) (f : Price) : Price :=
  fun w => cost m w t (high hi (tune m r f)) (tune m r f)

theorem collapse_value {m : ℕ} (hm : 1 < m) (r : Rule) (i : Bool) (x : Form) (f : Price) :
    x.root * (unit m:ℝ) + I.dot 1 (collapse m r i x) f =
    unit m * x.value (high i (tune m r f)) (tune m r f) := by
  rw [collapse,distribute_dot hm,I.dot_add]
  cases i <;> simp [Form.value,high] <;> ring

theorem step_value {m k : ℕ} (hm : 1 < m) {x : Form} (h : enough k x = true)
    (t : Mark) (hi : Bool) (a b : Rule) (f g : Price) :
    (step m k t hi a b x).value f g =
    unit m * ((den m:ℝ)^k * x.value (next m t false a f) (next m t hi b g)) := by
  simp only [enough,Bool.and_eq_true] at h
  have left := collapse_value hm a false (scatter m k t x.left) f
  have right := collapse_value hm b hi (scatter m k t x.right) g
  simp only [scatter,(walk_ok hm _).2,adjust_dot h.1,adjust_dot h.2] at left right
  unfold next
  simp only [step,Form.value,scatter]
  push_cast
  linarith only [left,right]

end
end HeapBounds.TermCheck.PrefixData.Reflect
#print axioms HeapBounds.TermCheck.PrefixData.Reflect.step_value
