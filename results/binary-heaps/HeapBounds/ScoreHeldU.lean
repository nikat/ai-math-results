import HeapBounds.ScoreHeldT

/-!
# U wins the first comparison

The guard B retains a candidate only when the active child returns
low. The untouched fifteen controls the subsequent low call.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Series
open Inventory.Lower.ThirtyOne
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

variable (q : ℝ)

theorem ret_score (y : seven.S) (z : seven.S ⊕ seven.Pending) :
    s15 q (seven.returned y z) = lift (s7 q) z * s7 q y := by
  cases z
  · rfl
  · exact (zero_mul _).symm

theorem guardB (later : Bool) (x y : seven.S) (o : fifteen.S) :
    fill q later (.e true (.d x y) o) =
    if later then (29/31)*(30/31)*kept q o*(14/15)*(v7 q x*s7 q y) else 0 := by
  let v := (fifteen.J true (.d x y)).out
  let w := (seven.low true x).out
  let top := v.eval fun z => score q later (.inl (.e true z o))
  let mid := v.eval fun z => score q later (d31 o (.inl z))
  let bot := w.eval fun z => score q later (d31 o (seven.returned y z))
  change (Prob.reciprocal 31).combine top
    ((Prob.reciprocal 30).combine top ((Prob.reciprocal 15).combine mid bot)) = _
  have m (z : fifteen.Known) : s15 q (.inl z) = 0 := rfl
  have l (z : seven.S ⊕ seven.Pending) := score_d q later o (seven.returned y z)
  cases later <;>
    simp only [top,mid,bot,l,score_e,score_d,m,ret_score,v,w,v7,Dist.const,Dist.mul,
      Dist.scale_right,Bool.false_eq_true,ite_false,ite_true,Prob.combine,Prob.reciprocal] <;>
    push_cast <;> ring

theorem guardB_mean (later : Bool) (i j : ℕ) (o : fifteen.S) :
    (seven.high true (sevenOf i)).out.eval
      (fun z => fill q later (.e true (.d z (sevenOf j)) o)) =
    if later then (29/31)*(30/31)*kept q o*(14/15)*(Score.once q i*Score.mark q j)
    else 0 := by
  cases later
  · simp only [guardB,Bool.false_eq_true,ite_false,Dist.const]
  · simp only [guardB,ite_true,Dist.mul,Dist.scale_right,mark_eq]
    rw [← post_eq]
    rfl

theorem pair_mean (later : Bool) (i j : ℕ) (ex : Bool) (p : Dist fifteen.S) :
    p.eval (fun z => fill q later (.d (node i j ex) z)) =
      Score.plainPair q later i j ex (p.eval (s15 q)) (p.eval (v15 q)) := by
  cases later <;> simp only [fill_node,Score.plainPair,Score.mergeScore,
    Bool.false_eq_true,ite_false,ite_true,div_eq_inv_mul,Dist.mul,Dist.add]

def upper (w o : ℕ) :=
  (seven.high true (sevenOf w)).out.map (fun z => d15 z (sevenOf o))

def lower (w o : ℕ) : Dist fifteen.S :=
  (seven.low true (sevenOf w)).out.map (fun z => seven.returned (sevenOf o) z)

theorem upper_s (w o : ℕ) : (upper w o).eval (s15 q) = 0 := by
  simp only [upper,Dist.map,s15_d,Dist.const]

theorem upper_v (w o : ℕ) :
    (upper w o).eval (v15 q) = (14/15)*(Score.once q w*Score.mark q o) :=
  reached_eq q w o

theorem lower_s (w o : ℕ) :
    (lower w o).eval (s15 q) = Score.once q w*Score.mark q o := by
  change (seven.low true (sevenOf w)).out.eval
    (fun z => s15 q (seven.returned (sevenOf o) z)) = _
  simp only [ret_score,Dist.scale_right,mark_eq]
  rw [← v7,once_eq]

theorem lower_v (w o : ℕ) : (lower w o).eval (v15 q) = Score.fromLow q w o :=
  below_eq q w o

def uRate (later : Bool) (w o i j : ℕ) (ex : Bool) :=
  let v := Score.once q w * Score.mark q o
  (14/30)*Score.plainPair q later i j ex v (Score.fromLow q w o) +
    (1/30)*Score.plainPair q later i j ex 0 ((14/15)*v) +
    (if later then (15/(29*30))*(29/31)*(30/31)*Score.visit q i j ex*(14/15)*v else 0)

theorem uRate_eq (later : Bool) (w o i j : ℕ) (ex : Bool)
    (hk : kept q (node i j ex) = v15 q (node i j ex)) :
    (15/29)*(onU (.d (sevenOf w) (sevenOf o)) (node i j ex) true).eval (score q later) =
      uRate q later w o i j ex := by
  let p := node i j ex
  change (15/29)*(Prob.reciprocal 30).combine
    ((seven.high true (sevenOf w)).out.eval
      (fun z => fill q later (.e true (.d z (sevenOf o)) p)))
    ((Prob.reciprocal 15).combine
      ((upper w o).eval (fun z => fill q later (.d p z)))
      ((lower w o).eval (fun z => fill q later (.d p z)))) = _
  unfold p
  rw [guardB_mean,hk,visit,pair_mean,pair_mean,upper_s,upper_v,lower_s,lower_v]
  cases later <;> simp only [uRate,Prob.combine,Prob.reciprocal,ite_true,ite_false,
    Bool.false_eq_true] <;> push_cast <;> ring

theorem delay_eq (w o : ℕ) (s : fifteen.S) :
    onU (.d (sevenOf w) (sevenOf o)) s (doDelay w) =
      onU (.d (sevenOf w) (sevenOf o)) s true := by
  rcases w with _|(_|(_|(_|w))) <;> rfl

theorem keep_two (j : ℕ) : kept q (node 2 j false) = v15 q (node 2 j false) := by
  change 1 * v15 q (node 2 j false) = _
  rw [one_mul]

theorem keep_skip : kept q (node 3 3 true) = v15 q (node 3 3 true) := by
  change 1 * v15 q (node 3 3 true) = _
  rw [one_mul]

theorem u_formula (later : Bool) (i j : ℕ) (skip : Bool) :
    Score.onU q later i j skip =
      uRate q later (opened skip i) (if skip || i == 2 then 2 else j)
        (if skip then 3 else 2) (if skip then 3 else if i = 2 then j else 2) skip := by
  have h (x y : ℕ) : (14/15)*(6/7)*Score.byLeaf x (q^2*Score.fresh q)
      (Score.fresh q) (q^3) q * Score.mark q y = (14/15)*(Score.once q x*Score.mark q y) := by
    rw [mul_comm (q^2) (Score.fresh q),Score.once]
    ring
  simp only [Score.onU,uRate,h]

theorem orient_eq (later : Bool) (i j : ℕ) :
    (15/29)*(orientation i j).eval (score q later) = Score.onU q later i j false := by
  rw [u_formula]
  unfold orientation
  dsimp only
  by_cases h : i = 2
  · subst i
    rw [ite_eq_left rfl]
    exact uRate_eq q later 2 2 2 j false (keep_two q j)
  · have hdelay : doDelay i = (i == 3) := by simp [doDelay,h]
    rw [ite_eq_right h,← hdelay,delay_eq]
    simp only [opened,h,beq_iff_eq,Bool.false_or,Bool.false_eq_true,ite_false]
    exact uRate_eq q later i j 2 2 false (keep_two q 2)

theorem skip_eq (later : Bool) :
    (15/29)*(onU held (code 18) true).eval (score q later) = Score.onU q later 3 3 true := by
  rw [u_formula]
  exact uRate_eq q later 2 2 3 3 true (keep_skip q)

end
end HeapBounds.Truncation.Concrete.Boundary.Series

