import HeapBounds.FacePrice

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option Elab.async false


def zero : Vec := ⟨0,0,0,0,0⟩
def add (v w : Vec) : Vec := ⟨v.a+w.a,v.b+w.b,v.c+w.c,v.d+w.d,v.e+w.e⟩
def mul (n : ℤ) (v : Vec) : Vec := ⟨n*v.a,n*v.b,n*v.c,n*v.d,n*v.e⟩
def val (z : Col) (v : Vec) : ℝ := get v z

theorem mul_ok (n : ℤ) (v : Vec) (z : Col) : val z (mul n v) = n * val z v := by
  cases z <;> simp [val,mul,get]
theorem add_ok (z : Col) (v w : Vec) : val z (add v w) = val z v + val z w := by
  cases z <;> simp [val,add,get]
theorem zero_ok (z : Col) : val z zero = 0 := by cases z <;> simp [val,zero,get]

def charge : S31 → Option Vec
  | .inl (.d x y) => look false x y
  | .inr (.u x y) => look true x y
  | _ => none

theorem charge_ok (x : S31) (z : Col) {v : Vec} (h : charge x = some v) :
    val z v = one * value (tag z) x := by
  rcases x with (⟨a,b⟩|⟨_,_,_⟩)|(⟨a,b⟩|⟨_,_⟩)
  · exact look_ok false a b z h
  · contradiction
  · exact look_ok true a b z h
  · contradiction

def keepAt (c : thirtyOne.Directed → ℕ) (i : ℕ) (x : S31) (n : ℕ) : Option Vec :=
  if Dist.eqClass c i (.d x dummy) then (charge x).map (mul n) else some zero

def money (z : Col) (x : S31) := (one:ℝ) * value (tag z) x

theorem keep_ok (c : thirtyOne.Directed → ℕ) (i : ℕ) (x : S31) (n : ℕ) (z : Col)
    {v : Vec} (h : keepAt c i x n = some v) :
    val z v = n * (Dist.indicator (Dist.eqClass c i) (.d x dummy) * money z x) := by
  unfold keepAt at h
  split at h
  · rename_i e
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [mul_ok,charge_ok x z hu,money,Dist.indicator,e]
  · rename_i e
    cases h
    simp [zero_ok,Dist.indicator,e]

def view (s : Source) (x : S31) (n : ℕ) : Option Vec :=
  match s with
  | .left0 => keepAt exposureClass 0 x n
  | .left1 => keepAt exposureClass 1 x n
  | .right0 => (Stake.level31.high true x).run add (keepAt losingClass 0) n
  | .right1 => (Stake.level31.high true x).run add (keepAt losingClass 1) n
  | _ => none

theorem view_ok (s : Source) (x : S31) (n : ℕ) (z : Col)
    {v : Vec} (h : view s x n = some v) :
    val z v = n * (one * focus s (value (tag z)) x) := by
  have a (c : thirtyOne.Directed → ℕ) (i : ℕ) (y : S31) (k : ℕ) (w : Vec)
      (e : keepAt c i y k = some w) :
      val z w = k * (one * (Dist.indicator (Dist.eqClass c i) (.d y dummy) * value (tag z) y)) := by
    rw [keep_ok c i y k z e,money]
    ring
  have b (i : ℕ) (e : (Stake.level31.high true x).run add (keepAt losingClass i) n = some v) :
      val z v = n * (one * lose i (value (tag z)) x) := by
    rw [lose,← Dist.mul]
    exact (Stake.level31.high true x).ok (val z) _ (add_ok z) (a losingClass i) e
  cases s <;> first | contradiction | exact a exposureClass 0 x n v h |
    exact a exposureClass 1 x n v h | exact b 0 h | exact b 1 h

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
