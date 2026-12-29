import HeapBounds.FirstValues

namespace HeapBounds.Truncation.Concrete.Count.Roll.First
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Weights were scaled once in the certified histograms. Check
exact divisibility on each leaf and add only integer numerators. -/
open Serial.Hist (Group rows eval Rows)

def sum (f : S31 → Part) : Serial.Hist.Rows → Option ℕ
  | [] => some 0
  | (x,n)::t =>
    match Adaptive.divide n (f x),sum f t with
    | some a,some b => some (a+b)
    | _,_ => none

theorem sum_ok {f : S31 → ℝ} (v : ∀ x, Value (f x)) (t : Serial.Hist.Rows) {n : ℕ}
    (h : sum (fun x => (v x).part) t = some n) :
    (n:ℝ) = eval f t := by
  induction t generalizing n with
  | nil =>
    cases h
    simp [eval]
  | cons p t ih =>
    rcases p with ⟨x,m⟩
    rw [sum] at h
    split at h
    · rename_i a b eq hb
      cases h
      rw [Nat.cast_add,Adaptive.divide_ok (v:=v x) eq,ih hb,eval]
    · contradiction

def agrees (r : Option ℕ) (z : ℤ) : Bool :=
  match r with
  | some a => decide ((a:ℤ) = z)
  | none => false

theorem agree_ok {f : S31 → ℝ} (v : ∀ x, Value (f x)) (t : Serial.Hist.Rows) {z : ℤ}
    (h : agrees (sum (fun x => (v x).part) t) z = true) :
    (z:ℝ) = scale0 * eval f t := by
  cases e : sum (fun x => (v x).part) t with
  | none => rw [e] at h; contradiction
  | some n =>
    rw [e] at h
    rw [← of_decide_eq_true (show decide ((n:ℤ) = z) = true from h)]
    rw [Int.cast_natCast,sum_ok v t e,scale0,Int.cast_one,one_mul]

def trial (g : Group) (z : Serial.Tag) :=
  agrees (sum (fun x => (amountV z x).part) (rows g)) (value0 g z)

def opened (g : Group) (z : Field) :=
  agrees (sum (fun x => (gateV z x).part) (rows g)) (gate0 g z)

end
end HeapBounds.Truncation.Concrete.Count.Roll.First
