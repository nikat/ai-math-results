import HeapBounds.AdaptiveProbe

namespace HeapBounds.Truncation.Concrete.Count.Adaptive
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

open Stake (V Slot)

inductive Family | picked | opened | winner | loser

def scale : Family → ℕ
  | .picked => Stake.seed * 32 * 64 / 9765
  | .opened => Stake.seed * 32 * 2 / 315
  | .winner | .loser => Stake.seed * 32 * 311 / 315

def measure : Family → Pay → ℝ
  | .picked => L
  | .opened => R
  | .winner => X
  | .loser => Y

def funds (s : Family) (x : thirtyOne.S) : ℕ :=
  match s with
  | .picked => if left31 x then 32 else 0
  | .opened => if right31 x then 32 else 0
  | .winner | .loser => Stake.units x

def play : Family → thirtyOne.S → ℕ → Option V
  | .picked | .winner => awardWinner
  | .opened | .loser => awardLoser

def value : Family → Pay → thirtyOne.S → ℝ
  | .picked | .winner => winner
  | .opened | .loser => loser

def invest (s : Family) (x : thirtyOne.S) (n : ℕ) :=
  if funds s x = 0 then some V.zero else play s x (n*funds s x)

theorem invest_ok (s : Family) (q : Slot) (x : thirtyOne.S) (n : ℕ) (v : V)
    (h : invest s x n = some v) :
    V.val q v = n * (funds s x * value s (fee q) x) := by
  unfold invest at h
  split at h
  · rename_i hz
    cases h
    simp [hz]
  rw [← mul_assoc,← Nat.cast_mul]
  cases s
  · exact winner_ok _ _ _ _ h
  · exact loser_ok _ _ _ _ h
  · exact winner_ok _ _ _ _ h
  · exact loser_ok _ _ _ _ h

theorem left_law (f : thirtyOne.S → ℝ) :
    law31.eval (fun x => Dist.indicator left31 x*f x) =
    (64/9765)*leftSide.eval (fun x => f (.inl x)) := by
  have hl : 0 < law31.probability left31 := by rw [left_probability]; norm_num
  have h := Dist.restore law31 left31 hl (asKnown thirtyOne default31) Sum.inl known_left f
  erw [← Dist.given_eval law31 left31 hl f,left_probability,mul_comm (64/9765:ℝ)]
  exact congrArg (· * (64/9765)) h.symm

theorem mean (s : Family) (f : Pay) :
    (Stake.seed:ℝ)*law31.eval (fun x => funds s x * value s f x) = scale s * measure s f := by
  have a (p : thirtyOne.S → Bool) (x : thirtyOne.S) :
      ((if p x then 32 else 0:ℕ):ℝ) = 32 * Dist.indicator p x := by
    cases h : p x <;> norm_num [h,Dist.indicator]
  cases s
  · simp only [value,funds,a left31,mul_assoc,Dist.mul,measure,L]
    erw [left_law (winner f)]
    norm_num [scale,Stake.seed]
    ring
  · simp only [value,funds,a right31,mul_assoc,Dist.mul,measure,R]
    erw [right_law (loser f)]
    norm_num [scale,Stake.seed]
    ring
  · simp only [value,funds,Stake.units_ok,mul_assoc,Dist.mul,residual_law,measure,X]
    norm_num [scale,Stake.seed]
    ring
  · simp only [value,funds,Stake.units_ok,mul_assoc,Dist.mul,residual_law,measure,Y]
    norm_num [scale,Stake.seed]
    ring

def evaluate (s : Family) := Stake.all31.run V.add (invest s) Stake.seed
def confirms (s : Family) (v : V) := Stake.check (evaluate s) fun y => y.same v

theorem checked {s : Family} {v : V} (h : confirms s v = true) (q : Slot) :
    V.val q v = scale s * measure s (fee q) := by
  obtain ⟨x,he,hx⟩ := Stake.witness (x:=evaluate s) (p:=fun y => y.same v) h
  rw [← V.eq hx,← mean]
  exact Stake.all31.ok _ _ (V.read_add q) (invest_ok s q) he

end
end HeapBounds.Truncation.Concrete.Count.Adaptive
