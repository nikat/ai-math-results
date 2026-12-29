import HeapBounds.FaceVisit

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false

open ScoreRoll (Kind group source afterLow slice seen)

def atTen (s : Source) (x : S31) (n : ℕ) :=
  if score31 x < 10 then some zero else view s x n

def allowedAt (s : Source) : S31 ⊕ P31 → ℕ → Option Vec
  | .inl x, n => if right31 x then some zero else atTen s x n
  | .inr _, _ => some zero

def takeRow (s : Source) (b : Bool) (x : S31) (n : ℕ) :=
  if b then (Stake.level31.low true x).run add (allowedAt s) n else atTen s x n

theorem atTen_ok (s : Source) (x : S31) (n : ℕ) (z : Col) {v : Vec}
    (h : atTen s x n = some v) :
    val z v = n * (one * slot 10 (focus s (value (tag z))) x) := by
  unfold atTen at h
  split at h
  · rename_i e
    cases h
    simp [zero_ok,slot,min_eq_right (le_of_lt e),e.ne]
  · rename_i e
    simpa [slot,min_eq_left (le_of_not_gt e)] using view_ok s x n z h

theorem take_ok (s : Source) (b : Bool) (x : S31) (n : ℕ) (z : Col) {v : Vec}
    (h : takeRow s b x n = some v) :
    val z v = n * (one * seen b 10 (focus s (value (tag z))) x) := by
  cases b
  · exact atTen_ok s x n z h
  · rw [seen,ite_eq_left rfl,← Dist.mul]
    refine (Stake.level31.low true x).ok (val z) _ (add_ok z) ?_ h
    intro y k w e
    cases y with
    | inr g => cases e; simp [zero_ok,receive]
    | inl y =>
      cases hy : right31 y
      · simp [allowedAt,hy] at e
        simpa [receive,hy] using atTen_ok s y k z e
      · simp [allowedAt,hy] at e
        subst w
        simp [zero_ok,receive,hy]

abbrev Reader := S31 → ℕ → Option Vec
def batch (f : Reader) : Hist.Rows → Option Vec
  | [] => some zero
  | (x,n)::xs =>
    match f x n, batch f xs with
    | some v,some w => some (add v w)
    | _,_ => none

theorem batch_ok (r : Reader) (f : S31 → ℝ) (z : Col)
    (good : ∀ x n {v}, r x n = some v → val z v = n * (one * f x))
    (t : Hist.Rows) {v : Vec} (h : batch r t = some v) :
    val z v = one * Hist.eval f t := by
  induction t generalizing v with
  | nil => cases h; simp [zero_ok,Hist.eval]
  | cons p t ih =>
    obtain ⟨x,n⟩ := p
    rw [batch] at h
    split at h
    · rename_i a b ea eb
      cases h
      rw [add_ok,good x n ea,ih eb,Hist.eval]
      ring
    · contradiction

def scan (s : Source) (c : Kind) (i : ℕ) :=
  if i < 10 then batch (view s) (slice c i)
  else batch (takeRow s (afterLow c)) (Hist.rows (group c))

def matchesAt (s : Source) (c : Kind) (i : ℕ) :=
  decide (scan s c i = some (mul one (tally s c i)))

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
