import HeapBounds.VisitBoundary
import HeapBounds.Frontier

namespace HeapBounds.Truncation.Concrete.Boundary
open Inventory.Lower.ThirtyOne
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

def stat (p : fifteen.Next → Bool) (x : fifteen.Directed) :=
    (fill31 x).probability p

def ul : seven.Next → Bool
  | .inr (.u x y) => uu x && uu y
  | _ => false

theorem ordinary (p : fifteen.Next → Bool) (x y : fifteen.S) :
    stat p (.d x y) =
      (1/(31:ℕ)) * (fifteen.high true x).out.eval (fun z => Dist.indicator p (fifteen.dir z y)) +
      (1-1/(31:ℕ)) * (fifteen.low true x).out.eval
        (fun z => Dist.indicator p (fifteen.returned y z)) := by
  rfl

theorem d_left (x y : fifteen.S) :
    stat left31 (.d x y) = (1/(31:ℕ)) * (fifteen.high true x).out.probability ul := by
  rw [ordinary]
  have drop : (fun z => Dist.indicator left31 (fifteen.returned y z)) =
      (fun _ => (0:ℝ)) := by
    funext z
    cases z <;> rfl
  have keep : (fun z => Dist.indicator left31 (fifteen.dir z y)) =
      Dist.indicator ul := by
    funext z
    cases z with
    | inl t => rfl
    | inr t => cases t <;> rfl
  rw [drop,keep,Dist.const,mul_zero,add_zero]
  rfl

theorem high_misses (x : fifteen.S) :
    (fifteen.high true x).out.probability ul = 0 := by
  cases x with
  | inl t =>
    change (fifteen.J true t).out.eval (fun _ => 0) = 0
    exact Dist.const _ _
  | inr z => cases z with
    | u a b =>
      change Prob.half.combine ((seven.high true a).out.eval (fun _ => 0))
        ((seven.high true b).out.eval (fun _ => 0)) = 0
      rw [Dist.const,Dist.const]
      simp [Prob.combine]
    | q a b =>
      change (seven.pendingH false a).out.eval (fun _ => 0) = 0
      exact Dist.const _ _

theorem plain_left (x y : fifteen.S) :
    stat left31 (.d x y) = 0 := by rw [d_left,high_misses,mul_zero]

/-- Keeping the guard does not create a left prefix. In branch B
a lower return exposes the untouched side, which must have code 12
for that prefix. -/
theorem guard_b (x : fifteen.Known) (y : fifteen.S) (h : ul y = false) :
    stat left31 (.e true x y) = 0 := by
  let v := (fifteen.J true x).out
  let w := (fifteen.K true x).out
  let top := v.eval (fun _ => (0:ℝ))
  let mid := v.eval (fun z => Dist.indicator left31 (fifteen.dir y (.inl z)))
  let bot := w.eval (fun z => Dist.indicator left31 (fifteen.dir y z))
  change (Prob.reciprocal 31).combine top
    ((Prob.reciprocal (2*15)).combine top ((Prob.reciprocal 15).combine mid bot)) = 0
  have e (z : fifteen.S) : Dist.indicator left31 (fifteen.dir y z) = 0 := by
    have eq : left31 (fifteen.dir y z) = ul y := by
      cases y with
      | inl t => rfl
      | inr t => cases t <;> rfl
    unfold Dist.indicator
    rw [eq,h]
    rfl
  simp only [top,mid,bot,e,Dist.const,Prob.combine,mul_zero,add_zero]

theorem guard_a (x : fifteen.Known) (y : fifteen.S) :
    stat left31 (.e false x y) = (29/31) * (fifteen.K true x).out.probability ul := by
  let v := (fifteen.J true x).out
  let w := (fifteen.K true x).out
  let top := v.eval (fun _ => (0:ℝ))
  let bot := w.eval (fun z => Dist.indicator left31 (fifteen.dir z y))
  change (Prob.reciprocal 31).combine top ((Prob.reciprocal (2*15)).combine top bot) = _
  have eq : bot = (fifteen.K true x).out.probability ul := by
    apply congrArg w.eval
    funext z
    cases z with
    | inl t => rfl
    | inr t => cases t <;> rfl
  rw [eq]
  simp only [top,Dist.const,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem onU_prob (x : fifteen.Known) (y : fifteen.S) (delay : Bool) (h : ul y = false) :
    (onU x y delay).probability left31 = 0 := by
    let v := (fifteen.J delay x).out
    let w := (fifteen.K delay x).out
    change (Prob.reciprocal 30).combine
      (v.eval (fun z => stat left31 (.e true z y)))
      ((Prob.reciprocal 15).combine (v.eval (fun z => stat left31 (.d y (.inl z))))
        (w.eval (fun z => stat left31 (.d y z)))) = 0
    simp only [guard_b _ _ h,plain_left,Dist.const,Prob.combine,mul_zero,add_zero]

def first : fifteen.Known := Level.Directed.d (a := seven) (sevenOf 0) (sevenOf 2)

theorem reaches_first (f : fifteen.Known → ℝ) :
    (fifteen.J false held).out.eval f = f first := by
  change Prob.half.combine (f first) (f first) = f first
  unfold Prob.combine
  ring

theorem lower_hit : (fifteen.K true first).out.probability ul = 4/7 := by
  change (Prob.reciprocal 7).combine 0 ((Prob.reciprocal 3).combine 0 1) = (4:ℝ)/7
  norm_num [Prob.combine,Prob.reciprocal]

theorem onT_prob (y : fifteen.S) :
    (onT y).probability left31 = (1/30)*(29/31)*(4/7) := by
  change (Prob.reciprocal 30).combine
    ((fifteen.J false held).out.eval (fun z => stat left31 (.e false z y)))
    ((fifteen.K false held).out.eval (fun z => stat left31 (.d z y))) = _
  rw [reaches_first,guard_a,lower_hit]
  simp only [plain_left,Dist.const,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem orientation_prob (i j : ℕ) : (orientation i j).probability left31 = 0 := by
  unfold orientation
  dsimp only
  split <;> apply onU_prob <;> rfl

theorem held_left (c : ℕ) : (heldOutput c).probability left31 = left c := by
  let i := c%25/5
  let j := c%5
  let alt := if c = 18 then onU held (code c) true
    else if c < 25 then Dist.mix Prob.half (orientation i j) (orientation j i)
    else orientation i j
  have ha : alt.probability left31 = 0 := by
    unfold alt
    split
    · next h => subst c; apply onU_prob; rfl
    · split
      · change Prob.half.combine ((orientation i j).probability left31)
          ((orientation j i).probability left31) = 0
        rw [orientation_prob,orientation_prob]
        simp [Prob.combine]
      · exact orientation_prob i j
  change (Prob.ratio 14 29 (by decide)).combine
    ((onT (code c)).probability left31) (alt.probability left31) = _
  rw [ha,onT_prob]
  norm_num [Prob.ratio,Prob.combine,left]

theorem pair_left (i j : ℕ) : (normalPair i j).probability left31 = 0 := by
  change Prob.half.combine (stat left31 (.d (code i) (code j)))
    (stat left31 (.d (code j) (code i))) = 0
  simp [plain_left,Prob.combine]

theorem left_probability : law31.probability left31 = 64/9765 := by
  rw [← left_exact]
  change law31.eval (Dist.indicator left31) = combine left 0 0
  rw [law31_eval]
  change combine (fun c => (heldOutput c).probability left31) ((normalPair 13 18).probability left31)
    ((normalPair 13 13).probability left31) = _
  rw [funext held_left,pair_left,pair_left]

end
end HeapBounds.Truncation.Concrete.Boundary

#print axioms HeapBounds.Truncation.Concrete.Boundary.left_probability
