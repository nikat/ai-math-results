import HeapBounds.VisitBoundary
import HeapBounds.Frontier

/-!
# Right-prefix mass for the concrete law of 31-key states

The indicator is evaluated through the vacant-root call, retaining the
winner of the two sevens whenever a guard is preserved. The resulting
probabilities agree with the per-code rates in Prices31.
-/
namespace HeapBounds.Truncation.Concrete.Boundary
open Inventory.Lower.ThirtyOne
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

namespace RightProof

def mass (d : Dist thirtyOne.S) := d.probability right31
def test (x : fifteen.Directed) := mass (fill31 x)

def hit : seven.Next → Bool
  | .inl t => r15 t
  | _ => false

def h15 (x : fifteen.S) := (fifteen.high true x).out.probability hit
def h7 (x : seven.S) := (seven.high true x).out.probability r7

theorem keep (x y : fifteen.S) :
    Dist.indicator right31 (fifteen.dir x y) = Dist.indicator hit x := by
  cases x <;> rfl

theorem ordinary (x y : fifteen.S) :
    test (.d x y) = (1/31)*h15 x := by
  change (Prob.reciprocal 31).combine
    ((fifteen.high true x).out.eval fun z => Dist.indicator right31 (fifteen.dir z y))
    ((fifteen.low true x).out.eval fun z => Dist.indicator right31 (fifteen.returned y z)) = _
  have drop (z : fifteen.S ⊕ fifteen.Pending) :
      Dist.indicator right31 (fifteen.returned y z) = 0 := by
    cases z <;> rfl
  simp only [drop,keep,Dist.const,Prob.combine,Prob.reciprocal,mul_zero,add_zero]
  push_cast
  rfl

theorem guardA (x y : seven.S) (o : fifteen.S) :
    test (.e false (.d x y) o) = (2/31)*h7 x := by
  let lo := (seven.low true x).out
  change (Prob.reciprocal 31).combine (h7 x) ((Prob.reciprocal 30).combine (h7 x)
    (lo.eval (fun z => Dist.indicator right31 (fifteen.dir (seven.returned y z) o)))) = _
  have drop (z : seven.S ⊕ seven.Pending) :
      Dist.indicator right31 (fifteen.dir (seven.returned y z) o) = 0 := by
    cases z <;> rfl
  simp only [drop,Dist.const,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem guardB (x y : seven.S) (o : fifteen.S) (ho : hit o = false) :
    test (.e true (.d x y) o) = (2/31)*h7 x := by
  let hi := (fifteen.J true (.d x y)).out
  let lo := (fifteen.K true (.d x y)).out
  change (Prob.reciprocal 31).combine (h7 x) ((Prob.reciprocal 30).combine (h7 x)
    ((Prob.reciprocal 15).combine
      (hi.eval fun z => Dist.indicator right31 (fifteen.dir o (.inl z)))
      (lo.eval fun z => Dist.indicator right31 (fifteen.dir o z)))) = _
  have h : Dist.indicator hit o = 0 := by simp [Dist.indicator,ho]
  simp only [keep,h,Dist.const,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem directed (x y : seven.S) : h15 (seven.dir x y) = h7 x := rfl

theorem plain (x y : seven.S) :
    h15 (seven.unknown x y) = Prob.half.combine (h7 x) (h7 y) := rfl

theorem seven_chart (j : ℕ) : h7 (sevenOf j) = known j := by
  rcases j with _|(_|(_|(_|j)))
  · change (1:ℝ) = _
    norm_num [known]
  · change (1:ℝ) = _
    norm_num [known]
  · change Prob.half.combine 0 0 = _
    norm_num [known,Prob.half,Prob.combine,Prob.reciprocal]
  · change Prob.half.combine 0 1 = _
    norm_num [known,Prob.half,Prob.combine,Prob.reciprocal]
  · change Prob.half.combine 1 1 = _
    norm_num [known,Prob.half,Prob.combine,Prob.reciprocal]

/-- A high visit can change the direction information of the winning
triple. The next high test sees the updated state. -/
theorem post (j : ℕ) :
    (seven.high (doDelay j) (sevenOf j)).out.eval h7 = nextKnown j := by
  rcases j with _|(_|(_|(_|j)))
  · change (1:ℝ) = _
    norm_num [nextKnown,doDelay]
  · change (1:ℝ) = _
    norm_num [nextKnown,doDelay]
  · change Prob.half.combine 0 0 = _
    norm_num [nextKnown,doDelay,known,Prob.half,Prob.combine,Prob.reciprocal]
  · change Prob.half.combine 0 1 = _
    norm_num [nextKnown,doDelay,known,Prob.half,Prob.combine,Prob.reciprocal]
  · have e : doDelay (j+4) = false := by simp [doDelay]
    rw [nextKnown,e,ite_eq_right (by decide)]
    change Prob.half.combine 1 1 = _
    norm_num [Prob.half,Prob.combine,Prob.reciprocal]

theorem above : (seven.high false (sevenOf 2)).out.eval h7 = 1 := by
  change Prob.half.combine 1 1 = _
  norm_num [Prob.half,Prob.combine,Prob.reciprocal]

/-- The two orientations give the same law on this input. The top
slot leads to Ddu. In the other six slots one triple is visited low. -/
theorem below : (seven.low false (sevenOf 2)).out.eval
    (fun z => h15 (seven.returned (sevenOf 2) z)) = belowKnown := by
  let avg := Prob.half.combine
  let p := avg 0 0
  let result := (Prob.reciprocal 7).combine (avg 1 p)
    ((Prob.reciprocal 3).combine (avg (avg 1 0) p) (avg p p))
  change avg result result = _
  norm_num [result,p,avg,Prob.half,Prob.combine,Prob.reciprocal,belowKnown]

theorem onT_mass (o : fifteen.S) :
    mass (onT o) = (29/30)*belowKnown/31 + (1/30)*(2/31) := by
  let v := sevenOf 2
  change (Prob.reciprocal 30).combine
    ((seven.high false v).out.eval fun z => test (.e false (.d z v) o))
    ((seven.low false v).out.eval fun z => test (.d (seven.returned v z) o)) = _
  have ret (z : seven.S ⊕ seven.Pending) :
      test (.d (seven.returned v z) o) = (1/31)*h15 (seven.returned v z) :=
    ordinary _ _
  simp only [guardA,ret,Dist.mul]
  simp only [v,above,below,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem onU_mass (x y : seven.S) (o : fifteen.S) (delay : Bool)
    (ho : hit o = false) :
    mass (onU (.d x y) o delay) =
      (1/30)*(2/31)*(seven.high delay x).out.eval h7 + (29/30)*(1/31)*h15 o := by
  let hi := (fifteen.J delay (.d x y)).out
  let lo := (fifteen.K delay (.d x y)).out
  change (Prob.reciprocal 30).combine
    ((seven.high delay x).out.eval fun z => test (.e true (.d z y) o))
    ((Prob.reciprocal 15).combine
      (hi.eval fun z => test (.d o (.inl z)))
      (lo.eval fun z => test (.d o z))) = _
  simp only [guardB _ _ _ ho,ordinary,Dist.const,Dist.mul,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem open_mass (i k : ℕ) (o : fifteen.S) (ho : hit o = false) :
    (15/29)*mass (onU (.d (sevenOf i) (sevenOf k)) o (doDelay i)) =
      (15/(29*30))*(2/31)*nextKnown i + (14/30+1/30)*h15 o/31 := by
  rw [onU_mass _ _ _ _ ho,post]
  ring

theorem closed (k : ℕ) : h15 (seven.dir (sevenOf 2) (sevenOf k)) = 0 := by
  rw [directed,seven_chart]
  norm_num [known]

theorem oriented (j k : ℕ) : (15/29)*mass (orientation j k) = rightU false j := by
  unfold orientation
  dsimp only
  by_cases h : j = 2
  · subst j
    rw [ite_eq_left rfl]
    change (15/29)*mass (onU (.d (sevenOf 2) (sevenOf 2))
      (seven.dir (sevenOf 2) (sevenOf k)) (doDelay 2)) = _
    rw [open_mass 2 2 (seven.dir (sevenOf 2) (sevenOf k)) rfl,closed]
    simp [rightU,opened]
  · have dly : doDelay j = (j == 3) := by simp [doDelay,h]
    rw [ite_eq_right h,← dly]
    change (15/29)*mass (onU (.d (sevenOf j) (sevenOf k))
      (seven.dir (sevenOf 2) (sevenOf 2)) (doDelay j)) = _
    rw [open_mass j k (seven.dir (sevenOf 2) (sevenOf 2)) rfl,closed]
    simp [rightU,opened]

theorem code18 : h15 (code 18) = p18 := by
  change h15 (seven.unknown (sevenOf 3) (sevenOf 3)) = _
  rw [plain,seven_chart]
  unfold Prob.combine p18
  ring

theorem code13 : h15 (code 13) = p13 := by
  change h15 (seven.unknown (sevenOf 2) (sevenOf 3)) = _
  rw [plain,seven_chart,seven_chart]
  norm_num [p13,known,Prob.half,Prob.reciprocal,Prob.combine]

theorem skipped : (15/29)*mass (onU held (code 18) true) = rightU true 2 := by
  change (15/29)*mass (onU (.d (sevenOf 2) (sevenOf 2)) (code 18) (doDelay 2)) = _
  rw [open_mass 2 2 (code 18) rfl,code18]
  norm_num [rightU,opened,p18,known]
  ring

theorem fair (x y : Dist thirtyOne.S) :
    mass (Dist.mix Prob.half x y) = (mass x + mass y)/2 := by
  change Prob.half.combine (mass x) (mass y) = _
  simp only [Prob.half,Prob.reciprocal,Prob.combine]
  push_cast
  ring

theorem mix (x y : Dist thirtyOne.S) :
    mass (Dist.mix (Prob.ratio 14 29 (by decide)) x y) =
      (14/29)*mass x + (15/29)*mass y := by
  change (Prob.ratio 14 29 (by decide)).combine (mass x) (mass y) = _
  simp only [Prob.ratio,Prob.combine]
  push_cast
  ring

theorem per_code (c : ℕ) (hc : c < 50) : mass (heldOutput c) = right c := by
  unfold heldOutput right inspect
  dsimp only
  rw [mix,onT_mass]
  congr 1
  by_cases h : c = 18
  · subst c
    exact skipped
  · rw [ite_eq_right h]
    by_cases u : c < 25
    · rw [ite_eq_left u,ite_eq_right (Nat.not_le.mpr u),ite_eq_right h,
        Nat.mod_eq_of_lt u,fair,mul_div_assoc',mul_add,oriented,oriented]
      ring
    · have m : c%25 = c-25 := by omega
      rw [ite_eq_right u,ite_eq_left (Nat.le_of_not_gt u),m,oriented]

theorem pair (i j : ℕ) :
    mass (normalPair i j) = ordinaryRight (h15 (code i)) (h15 (code j)) := by
  rw [normalPair,fair]
  change (test (.d (code i) (code j)) + test (.d (code j) (code i)))/2 = _
  rw [ordinary,ordinary,ordinaryRight]
  ring

end RightProof

open RightProof
open Inventory.Lower.Fifteen.Allocation (ready_law)

theorem right_probability : law31.probability right31 = 2/315 := by
  change law31.eval (Dist.indicator right31) = _
  rw [law31_eval,← right_exact]
  change combine (fun c => mass (heldOutput c)) (mass (normalPair 13 18))
    (mass (normalPair 13 13)) = rightMass
  rw [pair,pair,code13,code18,rightMass]
  simp (disch := decide) only [combine,ready_law,per_code]

end
end HeapBounds.Truncation.Concrete.Boundary

#print axioms HeapBounds.Truncation.Concrete.Boundary.right_probability
