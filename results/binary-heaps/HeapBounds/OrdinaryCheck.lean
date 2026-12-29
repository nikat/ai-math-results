import HeapBounds.OrdinaryStart
import HeapBounds.SerialCheck

namespace HeapBounds.Truncation.Concrete.Count.Serial.Plain
open Boundary TermCheck.Payload
noncomputable section
set_option maxRecDepth 90000
set_option maxHeartbeats 8000000
set_option Elab.async false

def test (v : Table) (d : ℤ) (e : Call) : Bool :=
  let k := e.word.count true
  let n := e.word.count false
  decide (k ≤ 2 ∧ n ≤ 8 ∧ e.word = Reduce.Short.form n k) &&
    equal (num v d k n) (denom d n) e.first

theorem letters (n k : ℕ) :
    Concrete.letters (Reduce.Short.form n k) = tail k n := by
  simp [Concrete.letters,Reduce.Short.form,tail,High.word]

theorem Valid.of_test {v : Table} {d : ℤ} (h : Valid v d) (e : Call) (ok : test v d e = true) :
    Execute.plain e = true := by
  let k := e.word.count true
  let n := e.word.count false
  rw [test,Bool.and_eq_true] at ok
  obtain ⟨bounds,matched⟩ := ok
  obtain ⟨hk,hn,word⟩ := of_decide_eq_true bounds
  have w : Concrete.letters e.word = tail k n :=
    (congrArg Concrete.letters word).trans (letters n k)
  have a : (num v d k n : ℝ) = denom d n * plainCost law63 (Concrete.letters e.word) := by
    rw [w]
    exact h.value_eq k n hk hn
  obtain ⟨p,eq⟩ := equal_price matched a
  exact Reduce.agree_of_price _ _ p eq

end
end HeapBounds.Truncation.Concrete.Count.Serial.Plain
