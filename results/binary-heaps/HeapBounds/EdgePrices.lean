import HeapBounds.EdgeJoint
import HeapBounds.FromSources

/-! For an exposed source only the high-only words and a single low
call occur. They need five one-coordinate observations. The other
three sources retain their full joint moments up to age two. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge
open Boundary TermCheck.PrefixData TermCheck.Payload Unique.Short
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
set_option Elab.async false

def Simple (v : Joint) (p : Law) :=
  (∀ k, k ≤ 2 → (v 0 0 (hTag k) .unit : ℝ) = den v * p.eval (fun t => read k t.1)) ∧
  (v 0 0 .t0 .unit : ℝ) = den v * p.eval (fun t => terminal 0 t.1) ∧
  (v 0 0 .unit .h0 : ℝ) = den v * p.eval (fun t => read 0 t.2)

theorem simple_of_aligned {v : Joint} {p : Law} (h : Aligned v false 0 0 p) : Simple v p := by
  refine ⟨fun k hk => ?_,h.left (by decide) (by decide) .t0,h.right (by decide) (by decide) .h0⟩
  rw [← hTag_eq hk]
  exact h.left (by decide) (by decide) _

def highN (v : Joint) (k : ℕ) : ℤ := k*den v + v 0 0 (hTag k) .unit + v 0 0 .unit .h0
def singleN (v : Joint) : ℤ := den v + v 0 0 .h1 .unit + 62*v 0 0 .t0 .unit + 63*v 0 0 .unit .h0

theorem Simple.high {v : Joint} {p : Law} (h : Simple v p) (k : ℕ) (hk : k ≤ 2) :
    (highN v k : ℝ) = den v * p.eval (observe (High.word k)) := by
  have r (t : Two) : observe (High.word k) t = k + read k t.1 + read 0 t.2 :=
    High.price_dir k t.1 t.2
  unfold highN
  push_cast
  rw [h.1 k hk,h.2.2,funext r,Dist.add,Dist.add,Dist.const]
  ring

theorem Simple.low {v : Joint} {p : Law} (h : Simple v p) :
    (singleN v : ℝ) = 63 * den v * p.eval (observe [.L]) := by
  have r (t : Two) : observe [.L] t =
      (1 + read 1 t.1 + 62 * terminal 0 t.1)/63 + read 0 t.2 := by
    change D (High.word 0) t.1 t.2 = _
    rw [base]
    simp
  have one : (v 0 0 .h1 .unit : ℝ) = den v * p.eval (fun t => read 1 t.1) := h.1 1 (by decide)
  unfold singleN
  push_cast
  rw [one,h.2.1,h.2.2,funext r]
  simp only [div_eq_inv_mul,Dist.add,Dist.const,Dist.mul]
  ring

def fraction (v : Joint) (u : Bool) (k : ℕ) : ℕ → ℤ × ℤ
  | 0 => (highN v k + (if u && k != 0 then den v else 0),den v)
  | n+1 => if u then (direct v k n false 0 0 + scale n*den v,scale n*den v)
    else (singleN v,63*den v)

def Valid (s : Source) (v : Joint) :=
  if unexposed s then Aligned v false 0 0 (projected s) else Simple v (projected s)

def allowed (u : Bool) (n k : ℕ) := u || n == 0 || (n == 1 && k == 0)

theorem fraction_ok {s : Source} {v : Joint} (h : Valid s v) (ho : s ≠ .oriented) (hs : s ≠ .safe)
    (n k : ℕ) (hn : n ≤ 3) (hk : k ≤ 2) (ha : allowed (unexposed s) n k = true) :
    ((fraction v (unexposed s) k n).1 : ℝ) = (fraction v (unexposed s) k n).2 *
      plainCost (inputs s) (tail k n) := by
  rw [Edge.exact s ho hs]
  unfold Valid at h
  have b : Simple v (projected s) := by split at h; exact simple_of_aligned h; exact h
  cases n with
  | zero =>
    simp only [tail,List.replicate_zero,List.nil_append,fraction,Int.cast_add,b.high k hk]
    cases hu : unexposed s <;> cases k <;> simp [debit,High.word,mul_add]
  | succ n =>
    cases hu : unexposed s
    · have e : n = 0 ∧ k = 0 := by simpa [allowed,hu] using ha
      obtain ⟨rfl,rfl⟩ := e
      simpa [fraction,tail,High.word,List.replicate_succ] using b.low
    · rw [ite_eq_left hu] at h
      have q : (direct v k n false 0 0 : ℝ) =
          scale n * den v * (projected s).eval (observe (.L :: tail k n)) :=
        direct_eq k hk n h (by omega) (by omega)
      have t : tail k (n+1) = .L :: tail k n := by simp [tail,List.replicate_succ]
      simp only [t,fraction,ite_true,Int.cast_add,q,Int.cast_mul,debit,List.cons_ne_nil,ite_false]
      ring

def check (v : Source → Joint) (e : Unique.Demand) :=
  let k := (Unique.bits e).count true
  let n := (Unique.bits e).count false
  let u := unexposed e.source
  let r := fraction (v e.source) u k n
  decide (k ≤ 2 ∧ n ≤ 3 ∧ Unique.bits e = Reduce.Short.form n k) &&
    allowed u n k && equal r.1 r.2 e.expected

theorem checked {v : Source → Joint} (hv : ∀ s, s ≠ .oriented → s ≠ .safe → Valid s (v s))
    (hc : independent.all (check v) = true) :
    independent.all Unique.test = true := by
  refine List.all_eq_true.mpr fun e he => ?_
  obtain ⟨ho,hs⟩ := of_decide_eq_true (List.mem_filter.mp he).2
  have h := List.all_eq_true.mp hc _ he
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨b,ha⟩,q⟩ := h
  obtain ⟨hk,hn,hw⟩ := of_decide_eq_true b
  have a := fraction_ok (hv e.source ho hs) ho hs _ _ hn hk ha
  obtain ⟨p,m⟩ := equal_price q a
  rw [← Plain.letters,← hw,Unique.word_of_bits] at m
  exact Reduce.agree_of_price _ _ p m

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge
