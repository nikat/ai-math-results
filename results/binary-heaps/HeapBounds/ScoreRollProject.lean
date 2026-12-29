import HeapBounds.ScoreRollCut

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
open Boundary
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false


def test (i : ℕ) (f : S31 → ℝ) (x : S31) :=
  if score31 x = i then f x else 0

def seen (b : Bool) (i : ℕ) (f : S31 → ℝ) (x : S31) :=
  if b then (thirtyOne.low true x).out.eval (receive i f) else slot i f x

theorem send_ok {i : ℕ} (hi : i < 10) (f : S31 → ℝ) (x : S31) (n : ℕ)
    {t : Hist.Rows} (h : send x n = some t) : Hist.eval (test i f) t = n * slot i f x := by
  unfold send at h
  split at h
  · rename_i hx
    cases h
    simp [Hist.eval,test,slot,min_eq_right (le_of_lt hx)]
  · rename_i hx
    cases h
    simp [Hist.eval,slot,min_eq_left (le_of_not_gt hx),show 10 ≠ i by omega]

theorem collect_ok {i : ℕ} (hi : i < 10) (f : S31 → ℝ) (b : Bool) (x : S31) (n : ℕ)
    {t : Hist.Rows} (h : collect b x n = some t) :
    Hist.eval (test i f) t = n * seen b i f x := by
  cases b
  · exact send_ok hi f x n h
  · refine (Stake.level31.low true x).ok _ (receive i f) (Hist.add_ok _) ?_ h
    intro z k t e
    cases z with
    | inr p =>
      cases e
      simp [Hist.eval,receive]
    | inl y =>
      cases hy : right31 y
      · simp [regularRow,hy] at e
        simpa only [receive,hy,Bool.false_eq_true,ite_false] using send_ok hi f y k e
      · simp [regularRow,hy] at e
        subst t
        simp [Hist.eval,receive,hy]

theorem walk_ok {i : ℕ} (hi : i < 10) (f : S31 → ℝ) (b : Bool) (s : Hist.Rows)
    {t : Hist.Rows} (h : walk b s = some t) :
    Hist.eval (test i f) t = Hist.eval (seen b i f) s := by
  induction s generalizing t with
  | nil => cases h; rfl
  | cons a s ih =>
    rcases a with ⟨x,n⟩
    rw [walk] at h
    split at h
    · rename_i r v hr hv
      cases h
      rw [Hist.add_ok,collect_ok hi f _ _ _ hr,ih hv,Hist.eval]
    · contradiction

theorem extract (i : ℕ) (f : S31 → ℝ) (s : Hist.Rows) :
    Hist.eval (test i f) s = Hist.eval f (s.filter fun p => score31 p.1 == i) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨x,n⟩
    by_cases h : score31 x = i <;> simp [Hist.eval,test,h,ih]

theorem with_check (c : Kind) (h : check c = true) (i : ℕ) (hi : i < 10) (f : S31 → ℝ) :
    (Hist.size (group c):ℝ) * source c i f = Hist.eval f (slice c i) := by
  obtain ⟨t,ht,he⟩ := Stake.witness (x := build c) (p := fun r => Hist.same r (support c)) h
  have hs : source c i f = Hist.value (group c) (seen (afterLow c) i f) := by cases c <;> rfl
  rw [hs,Hist.formula,← walk_ok hi f (afterLow c) (Hist.rows (group c)) ht,
    Hist.eq_of_same he,extract,slice]

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.ScoreRoll
