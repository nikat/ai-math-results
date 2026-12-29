import HeapBounds.ReflectLower

/-! Substitution of the level-five prices in the two higher levels.
Both cases are linear in the original signed table before clipping. -/
namespace HeapBounds.TermCheck.PrefixData.Reflect
open Truncation Routing.Fast Guard Guard.Letter Guard.Mark
noncomputable section

def firstLeft (m : ℕ) : Phase → Price → Price
  | .formation => next m (.D false) false .fair
  | .firstVisit => next m (.D false) false .vacant

def firstRight (m : ℕ) : Phase → Price → Price
  | .formation => next m (.D false) true .plain
  | .firstVisit => next m (.D false) true .vacant

def secondLeft : Phase → Price → Price
  | .formation => next 63 .U false .fair
  | .firstVisit => next 63 .U false .vacant

def secondRight := next 63 .U false .vacant

theorem first_value {m : ℕ} (hm : 1 < m) {x : Form} (h : enough 10 x = true)
    (p : Phase) (f g : Price) :
    (first m p x).value f g = unit m * ((den m:ℝ)^10 *
      x.value (firstLeft m p f) (firstRight m p g)) := by
  cases p
  · exact step_value hm h (.D false) true .fair .plain f g
  · exact step_value hm h (.D false) true .vacant .vacant f g

theorem second_value {x : Form} (h : enough 12 x = true)
    (p : Phase) (f g : Price) :
    (second p x).value f g = unit 63 * ((den 63:ℝ)^12 *
      x.value (secondLeft p f) (secondRight g)) := by
  cases p
  · exact step_value (m:=63) (by decide) h .U false .fair .vacant f g
  · exact step_value (m:=63) (by decide) h .U false .vacant .vacant f g

theorem up_pos {m : ℕ} (hm : 1 < m) (k : ℕ) {s : ℤ} (hs : 0 < (s:ℝ)) :
    0 < (up m k s:ℝ) := by
  have d := den_pos hm
  have pos : (1:ℝ) < m := by exact_mod_cast hm
  have q : (0:ℝ) < (m:ℝ)-1 := by linarith
  unfold up unit
  push_cast
  positivity

theorem root_ok {s : ℤ} {x : Form} {u v : ℕ} (hv : 0 < v) (h : x.root * v = s*u) :
    (x.root:ℝ) = s*((u:ℝ)/v) := by
  rw [← mul_div_assoc,eq_div_iff (show (v:ℝ) ≠ 0 by exact_mod_cast hv.ne')]
  exact_mod_cast h

theorem verify_ok {x : Form} {s : ℤ} {a b : Basis} {u v : ℕ}
    (h : verify x s u v a b = true) (hv : 0 < v) {z : ℝ} (hs : 0 < (s:ℝ))
    {f g : Price} (he : x.value f g = s*z) :
    z = (u:ℝ)/v + a.value f + b.value g := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  apply mul_left_cancel₀ hs.ne'
  rw [← he,Form.value,root_ok hv h.1.1,agrees_value h.1.2,agrees_value h.2]
  ring

theorem combined_ok {x : Form} {s : ℤ} {a : Basis} {u v : ℕ}
    (h : combined x s u v a = true) (hv : 0 < v) {z : ℝ} (hs : 0 < (s:ℝ))
    {f : Price} (he : x.value f f = s*z) :
    z = (u:ℝ)/v + a.value f := by
  simp only [combined,Bool.and_eq_true,decide_eq_true_eq] at h
  apply mul_left_cancel₀ hs.ne'
  rw [← he,Form.value,root_ok hv h.1,add_assoc,← I.dot_add,agrees_value h.2]
  ring

end
end HeapBounds.TermCheck.PrefixData.Reflect
#print axioms HeapBounds.TermCheck.PrefixData.Reflect.combined_ok
