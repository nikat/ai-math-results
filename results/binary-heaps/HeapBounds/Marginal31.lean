import HeapBounds.Conserve31

/-!
# Two observables before the 63-key formation

A high call may preserve an ordinary directed prefix of length three.
A low call can create a right candidate or a deferred return. Both
events in the latter case disqualify the return from the free pool.
We compute both marginals through a single linear functional.
-/
namespace HeapBounds.Truncation.Concrete.Boundary
open Inventory.Lower.ThirtyOne
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

namespace Marginal
open RightProof (h7 hit)

def prefix31 : fifteen.Next → Bool
  | .inl (.d (.inl (.d (.inl (.d _ _)) _)) _) => true
  | _ => false

def excluded : thirtyOne.S ⊕ thirtyOne.Pending → Bool
  | .inl x => right31 x
  | _ => true

def good (x : thirtyOne.S) := (thirtyOne.high true x).out.probability prefix31
def bad (x : thirtyOne.S) := (thirtyOne.low true x).out.probability excluded

def prefix15 : seven.Next → Bool
  | .inl (.d (.inl (.d _ _)) _) => true
  | _ => false

theorem prefix15_eq (x y : fifteen.S) :
    Dist.indicator prefix31 (fifteen.dir x y) = Dist.indicator prefix15 x := by
  rcases x with (⟨w,z⟩|⟨i,w,z⟩)|z
  · rcases w with (⟨u,v⟩|⟨i,u,v⟩)|v <;> rfl
  · rfl
  · rfl

theorem bad_known (x : fifteen.Directed) : bad (.inl x) = RightProof.test x := rfl

theorem good_guard (i : Bool) (x : seven.Directed) (y : fifteen.S) :
    good (.inl (.e i x y)) = 0 := by
  change (fifteen.J true x).out.eval (fun _ => 0) = 0
  exact Dist.const _ _

variable (a b : ℝ)

def value (x : thirtyOne.S) := a*good x + b*bad x

def q15 (x : fifteen.S) := a*(fifteen.high true x).out.probability prefix15 +
  b*((1/31)*RightProof.h15 x)

def q7 (x : seven.S) := a*(seven.high true x).out.probability triple.isD + b*((1/31)*h7 x)

theorem dir (x y : fifteen.S) : value a b (fifteen.dir x y) = q15 a b x := by
  have hi : good (fifteen.dir x y) = (fifteen.high true x).out.probability prefix15 := by
    change (fifteen.high true x).out.eval
      (fun z => Dist.indicator prefix31 (fifteen.dir z y)) = _
    simp only [prefix15_eq]
    rfl
  have lo : bad (fifteen.dir x y) = (1/31)*RightProof.h15 x := RightProof.ordinary _ _
  unfold value q15
  rw [hi,lo]

theorem plain (x y : fifteen.S) :
    value a b (fifteen.unknown x y) = (q15 a b x + q15 a b y)/2 := by
  have hi : good (fifteen.unknown x y) =
      Prob.half.combine (good (fifteen.dir x y)) (good (fifteen.dir y x)) := rfl
  have lo : bad (fifteen.unknown x y) =
      Prob.half.combine (bad (fifteen.dir x y)) (bad (fifteen.dir y x)) := rfl
  rw [← dir a b x y,← dir a b y x]
  simp only [value,hi,lo,Prob.half,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem q15_dir (x y : seven.S) : q15 a b (seven.dir x y) = q7 a b x := by
  have p (z : seven.S) : Dist.indicator prefix15 (seven.dir z y) =
      Dist.indicator triple.isD z := by
    rcases z with (⟨u,v⟩|⟨i,u,v⟩)|v <;> rfl
  change a*(seven.high true x).out.eval (fun z => Dist.indicator prefix15 (seven.dir z y)) +
    b*((1/31)*h7 x) = _
  simp only [p]
  rfl

theorem q15_plain (x y : seven.S) :
    q15 a b (seven.unknown x y) = (q7 a b x + q7 a b y)/2 := by
  have hi : (fifteen.high true (seven.unknown x y)).out.probability prefix15 =
      Prob.half.combine ((fifteen.high true (seven.dir x y)).out.probability prefix15)
        ((fifteen.high true (seven.dir y x)).out.probability prefix15) := rfl
  rw [← q15_dir a b x y,← q15_dir a b y x]
  simp only [q15,hi,RightProof.plain,RightProof.directed,Prob.half,Prob.combine,
    Prob.reciprocal]
  push_cast
  ring

def fill (t : fifteen.Directed) := (fill31 t).eval (value a b)
def j7 (delay : Bool) (x : seven.S) := (seven.high delay x).out.eval (q7 a b)
def k7 (delay : Bool) (x y : seven.S) :=
  (seven.low delay x).out.eval fun z => q15 a b (seven.returned y z)

def offset (x y : seven.S) :=
  (1/31)*j7 a b true x + (15/31)*((1/15)*j7 a b true x+(14/15)*k7 a b true x y)

theorem fill_dir (x y : seven.S) (s : fifteen.S) :
    fill a b (.d (seven.dir x y) s) = offset a b x y + (15/31)*q15 a b s := by
  let hi := (seven.high true x).out
  let lo := (seven.low true x).out
  change (Prob.reciprocal 31).combine
    (hi.eval fun z => value a b (fifteen.dir (seven.dir z y) s))
    ((Prob.reciprocal 15).combine
      (hi.eval fun z => value a b (fifteen.unknown (seven.dir z y) s))
      (lo.eval fun z => value a b (fifteen.unknown (seven.returned y z) s))) = _
  have dh (z : seven.S) := dir a b (seven.dir z y) s
  have uh (z : seven.S) := plain a b (seven.dir z y) s
  have ul (z : seven.S ⊕ seven.Pending) := plain a b (seven.returned y z) s
  simp only [dh,uh,ul,q15_dir,div_eq_inv_mul,Dist.mul,Dist.add,Dist.const]
  simp only [hi,lo,Prob.combine,Prob.reciprocal,offset,j7,k7]
  push_cast
  ring

theorem fill_plain (x y : seven.S) (s : fifteen.S) :
    fill a b (.d (seven.unknown x y) s) =
    (offset a b x y + offset a b y x)/2 + (15/31)*q15 a b s := by
  let f (u v : seven.S) := (fifteen.high true (seven.dir u v)).out.eval
    (fun z => value a b (fifteen.dir z s))
  let g (u v : seven.S) := (fifteen.low true (seven.dir u v)).out.eval
    (fun z => value a b (fifteen.returned s z))
  have d (u v : seven.S) : (Prob.reciprocal 31).combine (f u v) (g u v) =
      offset a b u v + (15/31)*q15 a b s := fill_dir a b u v s
  change (Prob.reciprocal 31).combine (Prob.half.combine (f x y) (f y x))
      (Prob.half.combine (g x y) (g y x)) = _
  have d₁ := d x y
  have d₂ := d y x
  simp only [Prob.half,Prob.combine,Prob.reciprocal] at *
  push_cast at *
  linarith

def post7 (delay : Bool) (x : seven.S) := (seven.high delay x).out.eval h7

theorem fill_A (x y : seven.S) (o : fifteen.S) :
    fill a b (.e false (.d x y) o) =
      (2/31)*b*(2/31)*post7 true x + (29/31)*k7 a b true x y := by
  let hi := (seven.high true x).out
  let lo := (seven.low true x).out
  let top := hi.eval fun z => value a b (.inl (.e false (.d z y) o))
  let bot := lo.eval fun z => value a b (fifteen.dir (seven.returned y z) o)
  change (Prob.reciprocal 31).combine top ((Prob.reciprocal 30).combine top bot) = _
  have h (z : seven.S) :
      value a b (.inl (.e false (.d z y) o)) = b*((2/31)*h7 z) := by
    rw [value,good_guard,bad_known,RightProof.guardA,mul_zero,zero_add]
  have l (z : seven.S ⊕ seven.Pending) := dir a b (seven.returned y z) o
  simp only [top,bot,h,l,Dist.mul,Prob.combine,Prob.reciprocal,hi,lo,post7,k7]
  push_cast
  ring

theorem fill_B (x y : seven.S) (o : fifteen.S) (ho : hit o = false) :
    fill a b (.e true (.d x y) o) =
      (2/31)*b*(2/31)*post7 true x + (29/31)*q15 a b o := by
  let hi := (seven.high true x).out
  let v := (fifteen.J true (.d x y)).out
  let w := (fifteen.K true (.d x y)).out
  let top := hi.eval fun z => value a b (.inl (.e true (.d z y) o))
  let mid := v.eval fun z => value a b (fifteen.dir o (.inl z))
  let bot := w.eval fun z => value a b (fifteen.dir o z)
  change (Prob.reciprocal 31).combine top
    ((Prob.reciprocal 30).combine top ((Prob.reciprocal 15).combine mid bot)) = _
  have h (z : seven.S) :
      value a b (.inl (.e true (.d z y) o)) = b*((2/31)*h7 z) := by
    rw [value,good_guard,bad_known,RightProof.guardB _ _ _ ho,mul_zero,zero_add]
  have l (z : fifteen.Known) := dir a b o (.inl z)
  simp only [top,mid,bot,h,l,dir,Dist.const,Dist.mul,Prob.combine,Prob.reciprocal,hi,post7]
  push_cast
  ring

theorem post_eq (x : seven.S) : post7 true x = h7 x := by
  rcases x with (⟨r,s⟩|⟨i,r,s⟩)| (⟨r,s⟩|⟨p,s⟩)
  · cases r <;> rfl
  · rfl
  · cases r <;> cases s <;> rfl
  · rfl

/-- Before the two root comparisons, only the untouched side is
present in the ordinary lower continuation. -/
theorem onU_eval (x y : seven.S) (o : fifteen.S) (delay : Bool)
    (ho : hit o = false) (c : ℝ)
    (hc : ∀ s, fill a b (.d o s) = c + (15/31)*q15 a b s) :
    (onU (.d x y) o delay).eval (value a b) =
      (1/30)*((2/31)*b*(2/31)*post7 delay x + (29/31)*q15 a b o) +
      (29/30)*(c+(15/31)*((1/15)*j7 a b delay x+(14/15)*k7 a b delay x y)) := by
  let hi := (seven.high delay x).out
  let lo := (seven.low delay x).out
  change (Prob.reciprocal 30).combine
    (hi.eval fun z => fill a b (.e true (.d z y) o))
    ((Prob.reciprocal 15).combine
      (hi.eval fun z => fill a b (.d o (seven.dir z y)))
      (lo.eval fun z => fill a b (.d o (seven.returned y z)))) = _
  have h (z : seven.S) := hc (seven.dir z y)
  have l (z : seven.S ⊕ seven.Pending) := hc (seven.returned y z)
  simp only [h,l,fill_B _ _ _ _ _ ho,post_eq,q15_dir,Dist.add,Dist.mul,Dist.const]
  simp only [hi,lo,Prob.combine,Prob.reciprocal,j7,k7,post7]
  push_cast
  ring

end Marginal
end
end HeapBounds.Truncation.Concrete.Boundary

