import HeapBounds.HighRegular
import HeapBounds.CloseGuard

/-!
# Cancellation of low continuations in the matched pairs

A low continuation in the left replacement receives a factor 61/63.
After multiplication by 30/61 this exactly equals its coefficient
30/63 in the ordinary orientation. The replacement on the right
exposes only the fixed high continuation on its low outcomes.
-/
namespace HeapBounds.Truncation.Concrete.Count.High
open Boundary
open Closing (F knownF no_debt)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem f_apply : knownF = (fun x : thirtyOne.Known => F (.inl x)) := rfl

def j (k : ℕ) (x : thirtyOne.Known) :=
  (thirtyOne.J true x).out.eval fun z => up k (.inl z)
def low (k : ℕ) (x : thirtyOne.Known) :=
  (thirtyOne.K true x).out.eval (up k)
def anchor (k : ℕ) := up k Closing.fixed

theorem directed (n : ℕ) (x : thirtyOne.Known) :
    let k := n+1
    D k (.inl x) Closing.fixed =
      (k:ℝ)+62/63 + (2*j k x + Closing.J x + 30*(low k x+Closing.K x)+31*anchor k)/63 := by
  let k := n+1
  let h := (thirtyOne.J true x).out
  let l := (thirtyOne.K true x).out
  change (Prob.reciprocal 63).combine
    (h.eval fun z => price k (dir (.inl z) Closing.fixed))
    ((Prob.reciprocal 31).combine
      (h.eval fun z => price (n+1) (both (.inl z) Closing.fixed))
      (l.eval fun z => price (n+1) (both z Closing.fixed))) = _
  simp only [k,price_dir,price_both,no_debt,div_eq_inv_mul,Dist.add,Dist.const,Dist.mul,
    Closing.J,Closing.K,f_apply,j,low,anchor,h,l,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem lower (k : ℕ) (x : thirtyOne.Known) :
    E k false x Closing.fixed = k + (2*j k x + 61*low k x)/63 := by
  let h := (thirtyOne.J true x).out
  let l := (thirtyOne.K true x).out
  let a := h.eval fun z => price k (guard false z Closing.fixed)
  change (Prob.reciprocal 63).combine a
    ((Prob.reciprocal 62).combine a (l.eval fun z => price k (dir z Closing.fixed))) = _
  simp only [a,price_guard,price_dir,no_debt,Dist.add,Dist.const,j,low,h,l,Prob.combine,
    Prob.reciprocal,Level.bit,Bool.false_eq_true,ite_false]
  push_cast
  ring

theorem upper (k : ℕ) (x : thirtyOne.Known) :
    E k true x Closing.fixed = Closing.E true x Closing.fixed +
      (65*k + 2*(j k x-Closing.J x)+61*anchor k)/63 := by
  let h := (thirtyOne.J true x).out
  let l := (thirtyOne.K true x).out
  let a := h.eval fun z => price k (guard true z Closing.fixed)
  let mid := h.eval fun z => price k (dir Closing.fixed (.inl z))
  let bot := l.eval fun z => price k (dir Closing.fixed z)
  change (Prob.reciprocal 63).combine a ((Prob.reciprocal 62).combine a
    ((Prob.reciprocal 31).combine mid bot)) = _
  rw [Closing.guard_mean]
  simp only [a,mid,bot,price_guard,price_dir,no_debt,Dist.add,Dist.const,j,Closing.J,
    Closing.guardPay,f_apply,h,l,anchor,Prob.combine,Prob.reciprocal,Level.bit,ite_true]
  push_cast
  ring

theorem right_step (x : fifteen.Directed) (h : right31 (.inl x) = true) (f : fifteen.Directed → ℝ) :
    (thirtyOne.J true x).out.eval f = f x := by
  rcases x with ⟨a,o⟩|⟨i,t,o⟩
  · cases a with
    | inl t =>
      obtain ⟨y,z,rfl⟩ := Join.right_shape t h
      rfl
    | inr t => contradiction
  · obtain ⟨y,z,rfl⟩ := Join.right_shape t h
    rfl

theorem right_up (x : fifteen.Directed) (h : right31 (.inl x) = true) (n : ℕ) :
    up n (.inl x) = knownF x + n*Join.hi (.inl x) := by
  induction n with
  | zero => rw [up,Nat.cast_zero,zero_mul,add_zero]; rfl
  | succ n ih =>
    change Join.hi (.inl x) + (thirtyOne.J true x).out.eval (fun z => up n (.inl z)) = _
    erw [right_step x h,ih]
    push_cast
    ring

def adjustL (k : ℕ) (x : thirtyOne.Known) :=
  (30/61)*E k false x Closing.fixed - D k (.inl x) Closing.fixed +
    (31/61)*knownF x - (31/63)*extra k (.inl x)

def adjustR (k : ℕ) (x : thirtyOne.Known) :=
  (31/61)*(E k true x Closing.fixed-knownF x) - (31/63)*extra k (.inl x)

def leftChange (k : ℕ) :=
  -(31/61)*(k:ℝ)-86/63-62/(61*63)*(anchor (k+1)-7)-31/63*anchor k

theorem left_adjust (n : ℕ) (x : fifteen.Directed) (h : left31 (.inl x) = true) :
    adjustL (n+1) x = leftChange (n+1) := by
  let k := n+1
  have e : j k x = anchor (k+1)+knownF x-7 := by
    have hu := left_extra (k+1) x h
    unfold extra at hu
    have hx : Join.hi (.inl x) = 7 := by
      obtain ⟨y,rfl⟩ := Marginal.left_shape x h
      let u := ((0:ℝ)+(2:ℕ))+(2:ℕ)
      let v := Prob.half.combine u u + (2:ℕ)
      change Prob.half.combine v v + (1:ℕ) = 7
      norm_num [u,v,Prob.combine,Prob.half,Prob.reciprocal]
    change Join.hi (.inl x) + j k x - anchor (k+1) - knownF x = 0 at hu
    rw [hx] at hu
    linarith
  obtain ⟨y,rfl⟩ := Marginal.left_shape x h
  unfold adjustL leftChange
  erw [directed n,lower,e,left_extra _ _ h,(Closing.left_debt y).1,(Closing.left_debt y).2]
  unfold k
  ring

def rightChange (k : ℕ) (fee : ℝ) :=
  (31/61)*((65*k+2*k*fee+61*anchor k)/63)-(31/63)*(k*fee-anchor k)

theorem right_adjust (k : ℕ) (x : fifteen.Directed) (h : right31 (.inl x) = true) :
    adjustR k x = rightChange k (Join.hi (.inl x)) := by
  have hj : j k x = up k (.inl x) := right_step x h (fun z => up k (.inl z))
  have hf : Closing.J x = knownF x := right_step x h knownF
  unfold adjustR rightChange extra
  erw [upper,Closing.right_debt x h,hj,hf,right_up x h]
  unfold knownF anchor
  ring

end
end HeapBounds.Truncation.Concrete.Count.High
