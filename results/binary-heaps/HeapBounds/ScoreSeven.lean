import HeapBounds.ScoreKernel

/-!
# Low visits of a seven-key block

For an unmarked winning triple the next low return is pending.
Its current finite score is kept, but its next low returns a deferred
object and makes no contribution to the second score.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Series
open Inventory.Lower.ThirtyOne
open Marginal (di un s0 s1 s2 s3 s4)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

variable (q : ℝ)

theorem mark_eq (i : ℕ) : s7 q (sevenOf i) = Score.mark q i := by
  rcases i with _|(_|(_|(_|i)))
  · rfl
  · rfl
  · change q^0 = _
    norm_num [Score.mark]
  · rfl
  · change q^4 = _
    norm_num [Score.mark]

theorem lowD (y : triple.S) :
    v7 q (di d y) =
    (6/7)*(Score.fresh q*q^tripleScore y) := by
  change (Prob.reciprocal 7).combine 0 ((Prob.reciprocal 3).combine
    (q^(2+tripleScore y)) (q^(0+tripleScore y))) = _
  simp only [Prob.combine,Prob.reciprocal,pow_add,pow_zero,Score.fresh]
  push_cast
  ring

theorem lowU (y : triple.S) : v7 q (di u y) = (6/7)*q^(1+tripleScore y) := by
  change (Prob.reciprocal 7).combine 0 (q^(1+tripleScore y)) = _
  simp only [Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem lowPair (x y : triple.S) :
    v7 q (un x y) = (v7 q (di x y)+v7 q (di y x))/2 := by
  change Prob.half.combine (v7 q (di x y)) (v7 q (di y x)) = _
  simp only [Prob.combine,Prob.reciprocal,Prob.half]
  push_cast
  ring

theorem lowQ (x : triple.Pending) (y : triple.S) : v7 q (.inr (.q x y)) = 0 := by
  let lo := (triple.clear false x).out.eval (fun _ => (0:ℝ))
  change Prob.half.combine lo lo = 0
  simp only [lo,Dist.const,Prob.combine,mul_zero,add_zero]

theorem once_eq (i : ℕ) : v7 q (sevenOf i) = Score.once q i := by
  rcases i with _|(_|(_|(_|i))) <;>
    (first | rw [s0] | rw [s1] | rw [s2] | rw [s3] | rw [s4]) <;>
    simp only [lowPair,lowD,lowU] <;>
    norm_num [Score.once,Score.byLeaf,tripleScore,d,u]
  ring

def two (x : seven.S) := (seven.low true x).out.eval (lift (v7 q))

theorem twoD (y : triple.S) : two q (di d y) =
    (Prob.reciprocal 7).combine (v7 q (di d y)) ((Prob.reciprocal 3).combine
      (v7 q (un d y)) (v7 q (un u y))) := by
  rfl

theorem twoU (y : triple.S) : two q (di u y) =
    (Prob.reciprocal 7).combine (v7 q (di u y)) 0 := by
  rw [← lowQ q () y]
  rfl

theorem twoPair (x y : triple.S) :
    two q (un x y) = (two q (di x y)+two q (di y x))/2 := by
  change Prob.half.combine (two q (di x y)) (two q (di y x)) = _
  simp only [Prob.combine,Prob.reciprocal,Prob.half]
  push_cast
  ring

theorem twice_eq (i : ℕ) : two q (sevenOf i) = Score.twice q i := by
  rcases i with _|(_|(_|(_|i))) <;>
    (first | rw [s0] | rw [s1] | rw [s2] | rw [s3] | rw [s4]) <;>
    simp only [twoPair,twoD,twoU,lowPair,lowD,lowU] <;>
    norm_num [Score.twice,Score.once,Score.byLeaf,tripleScore,d,u,Prob.combine,
      Prob.reciprocal] <;> ring

def post (f : seven.S → ℝ) (x : seven.S) := (seven.high true x).out.eval f

theorem postD (f : seven.S → ℝ) (x y : triple.S) :
    post f (di x y) = f (di x y) := by cases x <;> rfl

theorem postPair (f : seven.S → ℝ) (x y : triple.S) :
    post f (un x y) = (f (di x y)+f (di y x))/2 := by
  have h : post f (un x y) = Prob.half.combine (f (di x y)) (f (di y x)) := by
    cases x <;> cases y <;> rfl
  rw [h]
  simp only [Prob.combine,Prob.reciprocal,Prob.half]
  push_cast
  ring

theorem post_eq (i : ℕ) : post (v7 q) (sevenOf i) = Score.once q i := by
  rw [← once_eq]
  rcases i with _|(_|(_|(_|i))) <;>
    (first | rw [s0] | rw [s1] | rw [s2] | rw [s3] | rw [s4]) <;>
    simp only [postD,postPair,lowPair]

def remain7 (x : seven.S) := if r7 x then (0:ℝ) else v7 q x

theorem remainD (y : triple.S) : remain7 q (di d y) = 0 := rfl

theorem remainU (y : triple.S) : remain7 q (di u y) = v7 q (di u y) := rfl

theorem post_remain (i : ℕ) :
    post (remain7 q) (sevenOf i) = (6/7)*Score.byLeaf i 0 0 (q^3) q := by
  rcases i with _|(_|(_|(_|i))) <;>
    (first | rw [s0] | rw [s1] | rw [s2] | rw [s3] | rw [s4]) <;>
    simp only [postD,postPair,remainD,remainU,lowU] <;>
    norm_num [Score.byLeaf,tripleScore,d,u]
  ring

end
end HeapBounds.Truncation.Concrete.Boundary.Series

