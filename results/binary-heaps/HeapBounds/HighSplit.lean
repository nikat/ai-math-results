import HeapBounds.HighInput

/-!
# High-only visits separate at the two children

After an unexposed state picks a child, all further high calls go
to this same child. Pending outputs do not make another orientation
choice. Their untouched child contributes its completion price only.
-/
namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary Execute
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

open Closing (F knownF no_debt)

def dir (x y : thirtyOne.S) : layer5.S := thirtyOne.dir x y
def both (x y : thirtyOne.S) : layer5.S := thirtyOne.unknown x y
def guard (b : Bool) (x : thirtyOne.Known) (y : thirtyOne.S) : layer5.S := .inl (.e b x y)
def wait (x : thirtyOne.Pending) (y : thirtyOne.S) : layer5.S := .inr (.q x y)

theorem price0 (x : layer5.S) : price 0 x = unsealed.finish x := by
  change 0+unsealed.finish x = _
  rw [zero_add]

theorem price_step (n : ℕ) (x : layer5.S) :
    price (n+1) x = (unsealed.high true x).price (price n) := by
  unfold price word
  rw [List.replicate_succ,Machine.price]
  cases x <;> rfl

theorem price_dir (n : ℕ) (x y : thirtyOne.S) :
    price n (dir x y) = n + up n x + F y := by
  induction n generalizing x with
  | zero =>
    rw [price0,up,Nat.cast_zero,zero_add]
    rfl
  | succ n ih =>
    rw [price_step]
    let h := thirtyOne.high true x
    change h.fee+(1:ℕ) + h.out.eval (fun z => price n (dir z y)) =
      ((n+1:ℕ):ℝ)+(h.fee+h.out.eval (up n))+F y
    simp only [ih,Dist.add,Dist.const]
    push_cast
    ring

theorem price_guard (n : ℕ) (b : Bool) (x : thirtyOne.Known) (y : thirtyOne.S) :
    price n (guard b x y) = n*((Level.bit b+1:ℕ):ℝ) + up n (.inl x) + F y := by
  induction n generalizing x with
  | zero =>
    rw [price0,up,Nat.cast_zero,zero_mul,zero_add]
    rfl
  | succ n ih =>
    rw [price_step]
    let h := thirtyOne.J true x
    change h.fee + ((Level.bit b+1:ℕ):ℝ) + (1:ℕ) +
      h.out.eval (fun z => price n (guard b z y)) =
        ((n+1:ℕ):ℝ)*((Level.bit b+1:ℕ):ℝ) +
          (h.fee+(1:ℕ)+h.out.eval (fun z => up n (.inl z))) + F y
    simp only [ih,Dist.add,Dist.const]
    push_cast
    ring

theorem price_both (n : ℕ) (x y : thirtyOne.S) :
    price (n+1) (both x y) =
      (n:ℝ)+2+(up (n+1) x+F y+up (n+1) y+F x)/2 := by
  rw [price_step]
  let h (z : thirtyOne.S) := thirtyOne.high true z
  let go (z u : thirtyOne.S) := (h z).out.eval fun w => price n (dir w u)
  change Prob.half.combine ((h x).fee+(2:ℕ)) ((h y).fee+(2:ℕ)) +
    Prob.half.combine (go x y) (go y x) = _
  simp only [go,price_dir,Dist.add,Dist.const,up,Step.price,h,Prob.combine,
    Prob.half,Prob.reciprocal]
  push_cast
  ring

theorem price_wait (n : ℕ) (p : thirtyOne.Pending) (y : thirtyOne.S) :
    price n (wait p y) = price n (wait p Closing.fixed) + F y := by
  induction n generalizing p with
  | zero =>
    rw [price0,price0]
    let c := (thirtyOne.clear true p).price F
    change c+F y = c+F Closing.fixed+F y
    rw [no_debt,add_zero]
  | succ n ih =>
    rw [price_step,price_step]
    let h := thirtyOne.pendingH true p
    change h.fee + (1:ℕ) + h.out.eval (fun z => price n (wait z y)) =
      h.fee + (1:ℕ) + h.out.eval (fun z => price n (wait z Closing.fixed)) + F y
    have e : (fun z => price n (wait z y)) =
        fun z => price n (wait z Closing.fixed) + F y := funext ih
    rw [e,Dist.add,Dist.const,← add_assoc]

theorem up_shift (n : ℕ) (x y : fifteen.S) :
    up n (.inl (.d x y)) = up n (.inl (.d x (code 12))) + fifteen.finish y := by
  induction n generalizing x with
  | zero =>
    change fifteen.finish x+fifteen.finish y =
      fifteen.finish x+fifteen.finish (code 12)+fifteen.finish y
    have e : fifteen.finish (code 12) = 0 := by
      change ((0:ℝ)+0)+(0+0) = 0
      ring
    rw [e,add_zero]
  | succ n ih =>
    let h := fifteen.high true x
    change h.fee+(1:ℕ)+h.out.eval (fun z => up n (.inl (.d z y))) =
      h.fee+(1:ℕ)+h.out.eval (fun z => up n (.inl (.d z (code 12)))) + fifteen.finish y
    have e : (fun z : fifteen.S => up n (.inl (.d z y))) =
        fun z => up n (.inl (.d z (code 12)))+fifteen.finish y := funext ih
    rw [e,Dist.add,Dist.const,← add_assoc]

def extra (n : ℕ) (x : thirtyOne.S) := up n x - up n Closing.fixed - F x

theorem left_extra (n : ℕ) (l : fifteen.Directed) (h : left31 (.inl l) = true) :
    extra n (.inl l) = 0 := by
  obtain ⟨y,rfl⟩ := Marginal.left_shape l h
  unfold extra
  rw [up_shift]
  have e : F (.inl (.d (code 12) y)) = fifteen.finish y := by
    change (((0:ℝ)+0)+(0+0))+fifteen.finish y = _
    ring
  rw [e]
  change up n Closing.fixed + fifteen.finish y - up n Closing.fixed - fifteen.finish y = 0
  ring

end
end HeapBounds.Truncation.Concrete.Count.High

