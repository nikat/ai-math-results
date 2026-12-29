import HeapBounds.AdaptiveWeigh

namespace HeapBounds.Truncation.Concrete.Count.Adaptive.Open
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! A 31-key directed child receives an initial high run, followed
by an open low call, followed by another high run. -/
open High

def high (x : thirtyOne.Known) := (thirtyOne.J true x).fee + (1:ℕ)
def next (x : thirtyOne.Known) := (thirtyOne.J true x).out

def advance (f : Pay) : ℕ → Pay
  | 0 => f
  | m+1 => fun x => high x + (next x).eval (advance f m)

def K (k : ℕ) (x : thirtyOne.Known) : ℝ := (thirtyOne.K true x).price (up k)
def W (m k : ℕ) := advance (K k) m

theorem run_next (n : ℕ) (x : thirtyOne.Known) :
    run (n+1) x = high x + (next x).eval (run n) := by
  rw [run,up]
  rfl

theorem W_next (m k : ℕ) (x : thirtyOne.Known) :
    W (m+1) k x = high x + (next x).eval (W m k) := by rw [W,advance]; rfl

theorem W_front (m k : ℕ) (x : thirtyOne.Known) :
    W (m+1) k x = W 1 k x + m * (run 2 x - run 1 x) := by
  have fixed (y : thirtyOne.Known) (hy : Steady.Fixed next y) :
      ∀ n, W n k y = W 0 k y + n * (run 1 y - run 0 y) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [W_next,hy,ih,run_next,hy]
      push_cast
      ring
  have e : (next x).eval (W m k) =
      (next x).eval (fun y => W 0 k y + m * (run 1 y - run 0 y)) :=
    settled.known true x _ _ (fun y hy => fixed y hy m)
  rw [W_next,e,Dist.add,Dist.mul,Dist.sub,W_next,run_next 1,run_next 0]
  ring

theorem W_tail (m n : ℕ) (x : thirtyOne.Known) :
    W m (n+1) x = W m 1 x + n * (W m 2 x - W m 1 x) := by
  induction m generalizing x with
  | zero =>
    change K (n+1) x = K 1 x + n * (K 2 x - K 1 x)
    rw [K,K,K,Step.price,Step.price,Step.price,
      funext (fun y => step_fee y n),Dist.add,Dist.mul,Dist.sub]
    ring
  | succ m ih =>
    rw [W_next,funext ih,Dist.add,Dist.mul,Dist.sub,W_next,W_next]
    ring

def kValue (k : ℕ) (x : thirtyOne.Known) : Value (K k x) :=
  (Closing.bottom.Kfee true x).plus (Value.mean (level31.K true x) (upValue k))

def wValue : ∀ m k x, Value (W m k x)
  | 0,k,x => kValue k x
  | m+1,k,x => ((Closing.bottom.Jfee true x).plus (Value.ofNat 1)).plus
    (Value.mean (level31.J true x) (wValue m k))

end
end HeapBounds.Truncation.Concrete.Count.Adaptive.Open
