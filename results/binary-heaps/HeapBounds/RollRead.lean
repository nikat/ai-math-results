import HeapBounds.RollBridge

/-! Initial rows for the high charges. Every term depending on the
unvisited state is either its finish price or its high increment times
the regular-output probability of the visited state. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


def flag : X ⊕ G → ℝ
  | .inl _ => 1
  | .inr _ => 0

def normal (x : X) := (fifteen.low true x).out.eval flag

def H : ℕ → X → ℝ
  | 0 => fifteen.finish
  | k+1 => fun x => (fifteen.high true x).price (H k)

def inc (k : ℕ) (x : X) := H k x - H 0 x

def base : X := code 26

theorem base_zero : H 0 base = 0 := by
  change (((0:ℝ)+0)+(0+0)) = 0
  ring

def Gk (k : ℕ) (x : X) :=
  direct31 (Serial.read k) 0 x base - 15/31*normal x*inc k base

theorem regular_seed (x y : X) :
    direct31 Serial.regular 0 x y = (1+30*normal x)/31 := by
  let a := (fifteen.high true x).out
  let b := (fifteen.low true x).out
  have back (z : X ⊕ G) : Serial.regular (fifteen.returned y z) = flag z := by
    cases z with
    | inl r =>
      change Prob.half.combine
        ((fill31 (.d r y)).eval (fun _ => 1)) ((fill31 (.d y r)).eval (fun _ => 1)) = 1
      simp only [Dist.const]
      unfold Prob.combine
      ring
    | inr p =>
      let t := (fifteen.clear true p).out
      change Prob.half.combine (t.eval (fun _ => 0)) (t.eval (fun _ => 0)) = 0
      simp only [Dist.const]
      unfold Prob.combine
      ring
  have fixed (r : X) : Serial.regular (d r y) = 1 := (fill31 (.d r y)).const 1
  change (Prob.reciprocal 31).combine (a.eval fun r => Serial.regular (d r y))
    (b.eval fun z => Serial.regular (fifteen.returned y z)) = (1+30*b.eval flag)/31
  rw [funext fixed,funext back,Dist.const]
  unfold Prob.combine Prob.reciprocal
  push_cast
  ring

theorem read_dir (k : ℕ) (x y : X) :
    Serial.read k (d x y) = k + H k x + H 0 y := by
  induction k generalizing x with
  | zero =>
    rw [Nat.cast_zero,zero_add]
    rfl
  | succ k ih =>
    let h := fifteen.high true x
    change h.fee+(1:ℕ) + h.out.eval (fun z => Serial.read k (d z y)) =
      ((k+1:ℕ):ℝ)+(h.fee+h.out.eval (H k))+ H 0 y
    simp only [ih,Dist.add,Dist.const]
    push_cast
    ring

theorem read_both (k : ℕ) (x y : X) :
    Serial.read (k+1) (u x y) =
      (k:ℝ)+2+(H (k+1) x+H 0 y+H (k+1) y+H 0 x)/2 := by
  let h (z : X) := fifteen.high true z
  let go (z w : X) := (h z).out.eval fun r => Serial.read k (d r w)
  change Prob.half.combine ((h x).fee+(2:ℕ)) ((h y).fee+(2:ℕ)) +
    Prob.half.combine (go x y) (go y x) = _
  simp only [go,read_dir,Dist.add,Dist.const,Prob.combine,Prob.half,Prob.reciprocal]
  change _ = (k:ℝ)+2+((h x).price (H k)+H 0 y+(h y).price (H k)+H 0 x)/2
  unfold Step.price
  push_cast
  ring

theorem read_debt (k : ℕ) (p : G) (y : X) :
    Serial.read k (q p y) = Serial.read k (q p base) + H 0 y := by
  induction k generalizing p with
  | zero =>
    let c := (fifteen.clear true p).price fifteen.finish
    change c + H 0 y = c + H 0 base + H 0 y
    rw [base_zero,add_zero]
  | succ k ih =>
    let h := fifteen.pendingH true p
    change h.fee+(1:ℕ)+h.out.eval (fun z => Serial.read k (q z y)) =
      h.fee+(1:ℕ)+h.out.eval (fun z => Serial.read k (q z base)) + H 0 y
    rw [funext ih,Dist.add,Dist.const]
    ring

theorem read_back (k : ℕ) (y : X) (z : X ⊕ G) :
    Serial.read k (fifteen.returned y z) =
      Serial.read k (fifteen.returned base z) + H 0 y + (inc k y-inc k base)/2 * flag z := by
  cases z with
  | inr p =>
    rw [flag,mul_zero,add_zero]
    exact read_debt k p y
  | inl x =>
    change Serial.read k (u x y) = Serial.read k (u x base) + H 0 y + _ * 1
    cases k with
    | zero =>
      change H 0 x+H 0 y=H 0 x+H 0 base+H 0 y+(inc 0 y-inc 0 base)/2*1
      unfold inc
      rw [base_zero]
      ring
    | succ k =>
      rw [read_both,read_both,inc,inc,base_zero]
      ring

theorem read_seed (k : ℕ) (x y : X) :
    direct31 (Serial.read k) 0 x y =
      Gk k x + H 0 y + 15/31*normal x*inc k y := by
  let a := (fifteen.high true x).out
  let b := (fifteen.low true x).out
  let upper (v : X) := a.eval fun r => Serial.read k (d r v)
  let lower (v : X) := b.eval fun z => Serial.read k (fifteen.returned v z)
  have e : lower y = lower base + H 0 y + (inc k y-inc k base)/2 * normal x := by
    unfold lower
    rw [funext (read_back k y),Dist.add,Dist.add,Dist.const,Dist.mul]
    rfl
  have e' : upper y = upper base + H 0 y := by
    simp only [upper,read_dir,Dist.add,Dist.const,base_zero,add_zero]
  change (Prob.reciprocal 31).combine (upper y) (lower y) =
    (Prob.reciprocal 31).combine (upper base) (lower base) - 15/31*normal x*inc k base +
      H 0 y + 15/31*normal x*inc k y
  rw [e,e']
  unfold Prob.combine Prob.reciprocal
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Count.Roll

