import HeapBounds.JoinOrdinary

/-!
# Splitting the right prefix by its guard tag

The tag is read on the same output as the ordinary price. Only
guard-preserving calls can contribute to either tagged mass.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Join
open Inventory.Lower.ThirtyOne
open Marginal (di un s0 s1 s2 s3 s4)
open Series (d15 u15 d31 u31 node)
open Paid (H L)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

open RightProof (h7)
open Inventory.Lower.Fifteen.Allocation (ready_law)

def tagged (b : Bool) (x : thirtyOne.S) : ℝ :=
  match (x : fifteen.Next) with
  | .inl (.e i t _) => if b = i then Dist.indicator r15 t else 0
  | _ => 0

def seen (b : Bool) (t : fifteen.Directed) := (fill31 t).eval (tagged b)

theorem seen_d (b : Bool) (x y : fifteen.S) : seen b (.d x y) = 0 := by
  let h := (fifteen.high true x).out
  let l := (fifteen.low true x).out
  change (Prob.reciprocal 31).combine (h.eval fun _ => 0)
    (l.eval fun z => tagged b (fifteen.returned y z)) = 0
  have e (z : fifteen.S ⊕ fifteen.Pending) : tagged b (fifteen.returned y z) = 0 := by
    cases z <;> rfl
  simp only [e,Dist.const,Prob.combine,mul_zero,add_zero]

theorem seen_e (b i : Bool) (x y : seven.S) (s : fifteen.S) :
    seen b (.e i (.d x y) s) = if b = i then (2/31)*h7 x else 0 := by
  let top := (seven.high true x).out.eval fun z => tagged b (.inl (.e i (.d z y) s))
  let hi := (fifteen.J true (.d x y)).out.eval fun _ => (0:ℝ)
  let lo := (fifteen.K true (.d x y)).out.eval fun _ => (0:ℝ)
  have e : top = if b = i then h7 x else 0 := by
    by_cases h : b = i
    · have keep (z : seven.S) :
          tagged b (.inl (.e i (.d z y) s)) = Dist.indicator r7 z := by
        simp only [tagged,h,ite_true]
        rfl
      simp only [top,keep,ite_eq_left h]
      rfl
    · have drop (z : seven.S) : tagged b (.inl (.e i (.d z y) s)) = 0 := by
        simp [tagged,h]
      simp only [top,drop,ite_eq_right h,Dist.const]
  cases i
  · change (Prob.reciprocal 31).combine top ((Prob.reciprocal 30).combine top lo) = _
    rw [e]
    simp only [lo,Dist.const,Prob.combine,Prob.reciprocal]
    push_cast
    split <;> ring
  · change (Prob.reciprocal 31).combine top
      ((Prob.reciprocal 30).combine top ((Prob.reciprocal 15).combine hi lo)) = _
    rw [e]
    simp only [hi,lo,Dist.const,Prob.combine,Prob.reciprocal]
    push_cast
    split <;> ring

theorem t_tag (b : Bool) (s : fifteen.S) :
    (onT s).eval (tagged b) = if b then 0 else (1/30)*(2/31) := by
  change (Prob.reciprocal 30).combine
    ((fifteen.J false held).out.eval fun z => seen b (.e false z s))
    ((fifteen.K false held).out.eval fun z => seen b (.d z s)) = _
  rw [reaches_first]
  simp only [first,seen_d,seen_e,RightProof.seven_chart,Dist.const]
  cases b <;> norm_num [Prob.combine,Prob.reciprocal,known]

theorem u_tag (b : Bool) (w o : ℕ) (s : fifteen.S) :
    (onU (.d (sevenOf w) (sevenOf o)) s (doDelay w)).eval (tagged b) =
      if b then (1/30)*(2/31)*nextKnown w else 0 := by
  let x := sevenOf w
  let y := sevenOf o
  let v := (fifteen.J (doDelay w) (.d x y)).out
  let l := (fifteen.K (doDelay w) (.d x y)).out
  change (Prob.reciprocal 30).combine
    ((seven.high (doDelay w) x).out.eval fun z => seen b (.e true (.d z y) s))
    ((Prob.reciprocal 15).combine
      (v.eval fun z => seen b (.d s (.inl z))) (l.eval fun z => seen b (.d s z))) = _
  cases b <;> simp only [x,seen_d,seen_e,Bool.false_eq_true,ite_true,ite_false,
    Dist.const,Dist.mul,RightProof.post,Prob.combine,Prob.reciprocal] <;>
    push_cast <;> ring

theorem orient_tag (b : Bool) (i j : ℕ) :
    (orientation i j).eval (tagged b) = if b then (1/30)*(2/31)*nextKnown i else 0 := by
  unfold orientation
  dsimp only
  by_cases h : i = 2
  · subst i
    rw [ite_eq_left rfl]
    exact u_tag b 2 2 (d15 (sevenOf 2) (sevenOf j))
  · have hdelay : doDelay i = (i == 3) := by simp [doDelay,h]
    rw [ite_eq_right h,← hdelay]
    exact u_tag b i j (d15 (sevenOf 2) (sevenOf 2))

theorem held_tag (b : Bool) (c : ℕ) (hc : c < 50) :
    (heldOutput c).eval (tagged b) = if b then bRight c else aRight c := by
  have sk : (onU held (code 18) true).eval (tagged b) =
      if b then (1/30)*(2/31)*nextKnown 2 else 0 := u_tag b 2 2 _
  unfold heldOutput
  dsimp only
  by_cases h : c = 18
  · subst c
    rw [ite_eq_left rfl]
    simp only [Dist.mix,sk,t_tag,Prob.combine,Prob.ratio]
    cases b <;> norm_num [aRight,bRight,inspect,opened,nextKnown,doDelay,known]
  · rw [ite_eq_right h]
    by_cases u : c < 25
    · rw [ite_eq_left u,Nat.mod_eq_of_lt u]
      cases b <;> simp only [Dist.mix,orient_tag,t_tag,aRight,bRight,inspect,opened,
        ite_eq_right h,ite_eq_right (Nat.not_le.mpr u),Bool.false_eq_true,ite_true,
        ite_false,Prob.combine,Prob.ratio,Prob.reciprocal,Prob.half] <;> push_cast <;> ring
    · have m : c%25 = c-25 := by omega
      rw [ite_eq_right u,m]
      cases b <;> simp only [Dist.mix,orient_tag,t_tag,aRight,bRight,inspect,opened,
        ite_eq_left (Nat.le_of_not_gt u),Bool.false_eq_true,ite_true,ite_false,
        Prob.combine,Prob.ratio] <;> push_cast <;> ring

theorem pair_tag (b : Bool) (i j : ℕ) :
    (normalPair i j).eval (tagged b) = 0 := by
  change Prob.half.combine (seen b (.d (code i) (code j)))
    (seen b (.d (code j) (code i))) = 0
  rw [seen_d,seen_d,Paid.eqAvg]

theorem tagA : law31.eval (tagged false) = aMass := by
  rw [law31_eval,pair_tag,pair_tag,aMass]
  simp (disch := decide) only [combine,ready_law,held_tag,Bool.false_eq_true,ite_false]

theorem tagB : law31.eval (tagged true) = bMass := by
  rw [law31_eval,pair_tag,pair_tag,bMass]
  simp (disch := decide) only [combine,ready_law,held_tag,ite_true]

end
end HeapBounds.Truncation.Concrete.Boundary.Join

