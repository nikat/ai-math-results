import HeapBounds.RollDebt

/-! The only products in the pending adjustment are a probability and
an increment. The term is already averaged over the two orientations. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


def reserved (f : X → ℝ) : X ⊕ G → ℝ
  | .inl _ => 0
  | .inr p => (opening p).eval f

def owedPart (f : X → ℝ) (x : X) :=
  (fifteen.low true x).out.eval (reserved f)

def cross (a b x y z w : ℝ) := (a+b)/2 - 15/124*(x*y+z*w)

theorem correction_debt (k : ℕ) (p : G) (y : X) :
    correction k (q p y) =
      cross ((opening p).eval (adjust k)) (adjust k y)
        ((opening p).eval normal) (inc k y) ((opening p).eval (inc k)) (normal y) := by
  let c := opening p
  change Prob.half.combine (c.eval fun x => changeAt k (.inr (x,y)))
    (c.eval fun x => changeAt k (.inr (y,x))) =
      cross (c.eval (adjust k)) (adjust k y) (c.eval normal) (inc k y) (c.eval (inc k)) (normal y)
  simp only [change_pair,Dist.sub,Dist.scale_right,Dist.mul,Dist.const,
    cross,Prob.combine,Prob.half,Prob.reciprocal]
  push_cast
  ring

theorem correction_back (k : ℕ) (y : X) (z : X ⊕ G) :
    correction k (fifteen.returned y z) =
      cross (reserved (adjust k) z) ((1-flag z)*adjust k y)
        (reserved normal z) (inc k y) (reserved (inc k) z) (normal y) := by
  cases z with
  | inl x =>
    change correction k (u x y) = cross 0 ((1-1)*adjust k y) 0 _ 0 _
    rw [correction_both]
    unfold cross
    ring
  | inr p =>
    change correction k (q p y) = cross _ ((1-0)*adjust k y) _ _ _ _
    rw [sub_zero,one_mul]
    exact correction_debt k p y

theorem change_seed (k : ℕ) (x y : X) :
    direct31 (correction k) 0 x y =
      30/31*cross (owedPart (adjust k) x) ((1-normal x)*adjust k y)
        (owedPart normal x) (inc k y) (owedPart (inc k) x) (normal y) := by
  let a := (fifteen.high true x).out
  let b := (fifteen.low true x).out
  change (Prob.reciprocal 31).combine (a.eval fun r => correction k (d r y))
    (b.eval fun z => correction k (fifteen.returned y z)) = _
  rw [funext (correction_back k y)]
  simp only [correction_dir,a,b,cross,div_eq_mul_inv,Dist.sub,Dist.add,Dist.scale_right,
    Dist.mul,Dist.const,owedPart,normal,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem advance_terminal (k m : ℕ) (s : S31) :
    Serial.advance (Serial.terminal k) m s =
      Serial.advance Serial.fee m s + Serial.gap k +
      (Serial.advance (Serial.read 0) (m+1) s + Serial.advance (Serial.read k) (m+1) s)/2 +
      Serial.advance (correction k) m s := by
  induction m generalizing s with
  | zero => exact terminal_eq k s
  | succ m ih =>
    have e (f : S31 → ℝ) (i : ℕ) :
        Serial.advance f (i+1) s = (Serial.P s).eval (Serial.advance f i) := rfl
    rw [e,e,e,e,e,funext ih]
    simp only [div_eq_mul_inv,Dist.add,Dist.const,Dist.scale_right]

end
end HeapBounds.Truncation.Concrete.Count.Roll

