import HeapBounds.SerialLedger
import HeapBounds.SerialGuarded
import HeapBounds.ReduceRegular
import HeapBounds.AdaptiveReduced
import HeapBounds.EraseLaw

namespace HeapBounds.Truncation.Concrete.Count.Serial
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Reduced integer tests for every adaptive row. The only numerical
premise left at this point is the one-child moment table. -/
open TermCheck.Payload
set_option maxRecDepth 90000
set_option maxHeartbeats 25000000

def equal (n d : ℤ) (x : Slice) := decide (0 < d ∧ 0 < x.den ∧ n*x.den = d*x.num)

theorem equal_price {n d : ℤ} {r : ℝ} {x : Slice} (h : equal n d x = true)
    (e : (n:ℝ) = d*r) : 0 < x.den ∧ r = x.real := by
  obtain ⟨hd,hx,eq⟩ := of_decide_eq_true h
  refine ⟨hx,?_⟩
  have m : (n:ℝ)*x.den = d*x.num := by exact_mod_cast eq
  rw [e,mul_assoc] at m
  rw [Slice.real,eq_div_iff (by exact_mod_cast hx.ne')]
  exact mul_left_cancel₀ (by exact_mod_cast hd.ne') m

def test (e : Call) : Bool :=
  let k := e.word.count true
  let n := e.word.count false - 1
  decide (k ≤ 2 ∧ n ≤ 8 ∧ e.word = Reduce.Short.form (n+1) k) &&
    equal (guarded g0 baseDen table k n) (61*baseDen*scale n*den table) e.first &&
    equal (direct table k n false 0 0) (scale n*den table) e.control

theorem letters (n k : ℕ) :
    Concrete.letters (Reduce.Short.form (n+1) k) = .L :: tail k n := by
  simp [Concrete.letters,Reduce.Short.form,tail,High.word,List.replicate_succ]

theorem of_test (h : Valid table denominator) (e : Call) (ok : test e = true) :
    Execute.change e = true := by
  let k := e.word.count true
  let n := e.word.count false - 1
  rw [test,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨bounds,ha⟩,hc⟩ := ok
  obtain ⟨hk,hn,word⟩ := of_decide_eq_true bounds
  have ne : e.word ≠ [] := by rw [word]; simp [Reduce.Short.form]
  have w : Concrete.letters e.word = .L :: tail k n := congrArg Concrete.letters word |>.trans (letters n k)
  have a : (guarded g0 baseDen table k n : ℝ) =
      ((61*baseDen*scale n*den table:ℤ):ℝ) *
        plainCost (thirtyOne.initial first5 true) (Concrete.letters e.word) := by
    rw [w,← alt_cost]
    push_cast
    exact guarded_eq h k hk n hn
  have b : (direct table k n false 0 0 : ℝ) = ((scale n*den table:ℤ):ℝ) *
      plainCost (thirtyOne.initial first5 false) (Concrete.letters e.word) := by
    rw [w,← run_cost]
    push_cast
    exact direct_eq k hk n h.start (by rw [Nat.zero_add]; exact hn) (by rw [Nat.zero_add]; exact hn)
  obtain ⟨pa,ea⟩ := equal_price ha a
  obtain ⟨pc,ec⟩ := equal_price hc b
  rw [Execute.change,ite_eq_right ne,Bool.and_eq_true]
  exact ⟨Adaptive.agree_of_value _ _ pa ea,Adaptive.agree_of_value _ _ pc ec⟩

end
end HeapBounds.Truncation.Concrete.Count.Serial
