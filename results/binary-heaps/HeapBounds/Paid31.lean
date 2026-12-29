import HeapBounds.FormationFee

namespace HeapBounds.Truncation.Concrete.Boundary.Paid
open Inventory.Lower.ThirtyOne
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def keep (j : ℕ) := seven.dir (sevenOf 2) (sevenOf j)

theorem closed_free (j : ℕ) : direct (keep j) = closedPrice false := by
  rw [keep,direct_code]
  rfl

theorem closed_skip : direct (code 18) = closedPrice true := by
  change direct (seven.unknown (sevenOf 3) (sevenOf 3)) = _
  rw [plainU,direct_code]
  norm_num [directed,high,low,closedPrice,known,expose]

theorem u_price (i k : ℕ) (o : fifteen.S) (delay : Bool) :
    (uStep (.d (sevenOf i) (sevenOf k)) o delay).fee =
    (Prob.reciprocal 30).combine
      (high (expose i) (known i) delay + 1 + guarded true (if delay then known i else 1))
      ((Prob.reciprocal 15).combine
        (high (expose i) (known i) delay + 1 + direct o)
        (low (expose i) (known i) delay + direct o)) := by
  let h := seven.high delay (sevenOf i)
  let l := seven.low delay (sevenOf i)
  let y := sevenOf k
  change (Prob.reciprocal 30).combine
    (H delay (sevenOf i) + (1:ℕ) + h.out.eval (fun z => (vacant (.e true (.d z y) o)).fee))
    ((Prob.reciprocal 15).combine
      (H delay (sevenOf i) + (1:ℕ) + h.out.eval (fun _ => direct o))
      (L delay (sevenOf i) + l.out.eval (fun _ => direct o))) = _
  simp only [open_guard,Dist.const,h,post_guard,(visit7 _ _).1,(visit7 _ _).2,Nat.cast_one]

theorem u_mean (skip : Bool) (j k : ℕ) (o : fifteen.S) (hc : direct o = closedPrice skip) :
    let i := opened skip j
    (15/29)*(uStep (.d (sevenOf i) (sevenOf k)) o (doDelay i)).fee = uWins skip j := by
  dsimp only
  rw [u_price,hc,uWins]
  simp only [Prob.combine,Prob.reciprocal,nextKnown]
  push_cast
  ring

theorem orient_price (j k : ℕ) : (15/29)*(orient j k).fee = uWins false j := by
  unfold orient
  dsimp only
  split
  · next h =>
      subst j
      exact u_mean false 2 2 (keep k) (closed_free k)
  · next h =>
      have del : doDelay j = (j == 3) := by simp [doDelay,h]
      have e := u_mean false j k (keep 2) (closed_free 2)
      rw [← del]
      exact e

theorem skip_price :
    (15/29)*(uStep held (code 18) true).fee = uWins true 2 :=
  u_mean true 2 2 (code 18) closed_skip

def below (a : seven.S) := direct (seven.unknown a (sevenOf 2))

theorem t_low : (fifteen.K false held).out.eval direct =
    directed belowExposure belowKnown 1 := by
  let m : seven.S := triple.unknown d u
  let r := (Prob.reciprocal 7).combine (below (sevenOf 0))
    ((Prob.reciprocal 3).combine (below m) (below (sevenOf 2)))
  change Prob.half.combine r r = _
  rw [eqAvg]
  have swap : below m = below (sevenOf 3) := by
    have symm (a c : triple.S) : H true (triple.unknown a c) = H true (triple.unknown c a) ∧
        L true (triple.unknown a c) = L true (triple.unknown c a) := by
      rw [(unknown7 _ _ _).1,(unknown7 _ _ _).1,(unknown7 _ _ _).2,(unknown7 _ _ _).2]
      simp only [Prob.combine,Prob.half,Prob.reciprocal]
      push_cast
      constructor <;> ring
    have hs : H true m = H true (sevenOf 3) ∧ L true m = L true (sevenOf 3) := symm d u
    unfold below
    rw [plainU,plainU,dir,dir,dir,dir,hs.1,hs.2]
  unfold r
  rw [swap]
  simp only [below,plainU,direct_code]
  norm_num [Prob.combine,Prob.reciprocal,directed,high,low,belowExposure,belowKnown,expose,known]

theorem t_price (o : fifteen.S) : (14/29)*(tStep o).fee = tWins := by
  let a := sevenOf 2
  change (14/29)*(Prob.reciprocal 30).combine
    (H false (sevenOf 2) +
      (seven.high false a).out.eval (fun z => (vacant (.e false (.d z a) o)).fee))
    (L false (sevenOf 2) + (fifteen.K false held).out.eval
      (fun z => (vacant (.d z o)).fee)) = _
  simp only [open_guard,plain,a,post_guard,(visit7 _ _).1,(visit7 _ _).2]
  rw [t_low]
  norm_num [Prob.combine,Prob.reciprocal,tWins,expose,known]
  ring

theorem per_code (c : ℕ) (hc : c < 50) : (charged c).fee = fee c := by
  change (Prob.ratio 14 29 (by decide)).combine (tStep (code c)).fee (alt c).fee +
    initial c = fee c
  have e (x y : ℝ) : (Prob.ratio 14 29 (by decide)).combine x y = 14/29*x + 15/29*y := by
    simp only [Prob.combine,Prob.ratio]
    push_cast
    ring
  rw [e,t_price,initial,fee,inspect,alt]
  dsimp only
  by_cases h : c = 18
  · subst c
    rw [ite_eq_left rfl,skip_price]
    norm_num
    ring
  rw [ite_eq_right h]
  by_cases u : c < 25
  · have avg (i j : ℕ) :
        (15/29)*(Step.mix Prob.half (orient i j) (orient j i)).fee =
        (uWins false i + uWins false j)/2 := by
      rw [← orient_price i j,← orient_price j i]
      simp only [Step.mix,Prob.combine,Prob.half,Prob.reciprocal]
      push_cast
      ring
    rw [ite_eq_left u,avg,Nat.mod_eq_of_lt u]
    simp only [ite_eq_right (Nat.not_le.mpr u),ite_eq_right h]
    ring
  · have hm : c%25 = c-25 := by omega
    rw [ite_eq_right u,orient_price,hm]
    simp only [ite_eq_left (Nat.le_of_not_gt u)]
    ring

theorem closed13 : direct (code 13) = directed 1 p13 1 := by
  change direct (seven.unknown (sevenOf 2) (sevenOf 3)) = _
  rw [plainU,direct_code,direct_code]
  norm_num [directed,high,low,known,expose,p13]

theorem pair_price (i j : ℕ) :
    (pair i j).fee = 1 + (direct (code i) + direct (code j))/2 := by
  change Prob.half.combine (direct (code i)) (direct (code j)) + (1:ℕ) = _
  simp only [Prob.combine,Prob.half,Prob.reciprocal]
  push_cast
  ring

open Inventory.Lower.Fifteen.Allocation (ready_law)

theorem predicted_price : 304/9 + formation.fee = build := by
  change 304/9 + token.eval (fun t => (next t).fee) = _
  rw [token_eval]
  change 304/9 + combine (fun i => (charged i).fee) (pair 13 18).fee (pair 13 13).fee = _
  rw [pair_price,pair_price,closed13,closed_skip,build]
  simp (disch := decide) only [combine,ready_law,per_code]
  rfl

theorem joint_price (f : thirtyOne.S → ℝ) :
    304/9 + formation.price f = 8679843293/212388750 + law31.eval f := by
  rw [Step.price,← add_assoc,predicted_price,build_exact,same_output]

end
end HeapBounds.Truncation.Concrete.Boundary.Paid

#print axioms HeapBounds.Truncation.Concrete.Boundary.Paid.joint_price
