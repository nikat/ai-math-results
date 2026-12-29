import HeapBounds.ReflectDot

/-! The integer transition table implements all five marks for either
incoming letter. Charges are already multiplied by branch weights, so
the half-unit charge on a low guard never needs rounding. -/
namespace HeapBounds.TermCheck.PrefixData.Reflect
open Guard Guard.Letter Guard.Mark Guard.Law
noncomputable section

def Form.value (x : Form) (f g : Price) :=
  x.root + I.dot 1 x.left f + I.dot 1 x.right g

@[simp] theorem join_value (x y : Form) (f g : Price) :
    (join x y).value f g = x.value f g + y.value f g := by
  simp [Form.value,join]
  ring

@[simp] theorem weight_value (k : ℤ) (x : Form) (f g : Price) :
    (weight k x).value f g = k * x.value f g := by
  simp [Form.value,weight]
  ring

@[simp] theorem branch_value (k c : ℤ) (b : Bool) (a : Letter) (x : Form) (f g : Price) :
    (branch k c b a x).value f g =
    k * x.value (cond b f (fun v => f (a::v))) (cond b (fun v => g (a::v)) g) +
    c * (x.n:ℝ) := by
  cases b <;> simp [branch,Form.value] <;> ring

theorem den_eq {m : ℕ} (hm : 1 < m) :
    (den m:ℝ) = 2*(2*(m:ℝ)+1)*((m:ℝ)-1) := by
  unfold den
  rw [Nat.cast_mul,Nat.cast_sub hm.le]
  push_cast
  rfl

theorem den_pos {m : ℕ} (hm : 1 < m) : (0:ℝ) < den m := by
  rw [den_eq hm]
  have h : (1:ℝ) < m := by exact_mod_cast hm
  have : (0:ℝ) < (m:ℝ)-1 := by linarith
  positivity

theorem route_n {m : ℕ} (hm : 1 < m) {x : Mark → Form} {N : ℝ}
    (h : ∀ t, ((x t).n:ℝ) = N) (t : Mark) (a : Letter) :
    ((route m x t a).n:ℝ) = den m * N := by
  rw [den_eq hm]
  cases t with
  | U => cases a <;> simp [route,join,branch,h] <;> ring
  | D i =>
    cases a <;> simp [route,join,branch,h]
    ring
  | E i => cases i <;> cases a <;> simp [route,join,branch,h] <;> ring

set_option maxHeartbeats 1800000 in
theorem route_value {m : ℕ} (hm : 1 < m) {x : Mark → Form} {N : ℝ}
    (h : ∀ t, ((x t).n:ℝ) = N) (t : Mark) (a : Letter) (f g : Price) :
    (route m x t a).value f g = den m * eval (transitions m t a) (fun e =>
      e.charge * N + (x e.next).value (fun v => f (e.emit false v))
        (fun v => g (e.emit true v))) := by
  have pos : (1:ℝ) < m := by exact_mod_cast hm
  have n : (m:ℝ) ≠ 0 := by linarith
  have d : (m:ℝ)-1 ≠ 0 := by linarith
  have s : 2*(m:ℝ)+1 ≠ 0 := by linarith
  rw [den_eq hm]
  rcases t with _ | b | b
  · cases a <;> simp [route,transitions,Guard.ordinary,eval_append,eval_scale,h,
      Step.emit,highProb] <;> field_simp <;> ring
  · cases b <;> cases a <;> simp [route,transitions,Guard.ordinary,h,Step.emit,highProb]
      <;> field_simp <;> ring
  · cases b <;> cases a <;> simp [route,transitions,lower,q,bit,h,Step.emit]
      <;> field_simp <;> ring

end
end HeapBounds.TermCheck.PrefixData.Reflect
#print axioms HeapBounds.TermCheck.PrefixData.Reflect.route_value
