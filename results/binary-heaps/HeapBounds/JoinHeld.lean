import HeapBounds.JoinChart

/-!
# Ordinary prices after the two insertions into a held pair

When the guard survives, its open child has already had two high
returns. The two possible high returns have the same effect on the
winning triple as a single return. The second branch of the guard
instead leaves the unvisited child at the front.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Join
open Inventory.Lower.ThirtyOne
open Marginal (di un s0 s1 s2 s3 s4)
open Series (d15 u15 d31 u31 node)
open Paid (H L)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem guard_A (x y : seven.S) (s : fifteen.S) :
    fill (.e false (.d x y) s) =
    (2/31)*Series.post (guard false) x + (29/31)*follow x y := by
  let v := (seven.high true x).out
  let w := (seven.low true x).out
  let top := v.eval fun z => quote (.inl (.e false (.d z y) s))
  let bot := w.eval fun z => quote (d31 (seven.returned y z) s)
  change (Prob.reciprocal 31).combine top ((Prob.reciprocal 30).combine top bot) = _
  have e (z : seven.S ⊕ seven.Pending) := quote_d (seven.returned y z) s
  simp only [top,bot,quote_e,e,v,w,Series.post,follow,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem guard_B (x y : seven.S) (s : fifteen.S) :
    fill (.e true (.d x y) s) =
    (2/31)*Series.post (guard true) x + (29/31)*charge s := by
  let h := (seven.high true x).out
  let v := (fifteen.J true (.d x y)).out
  let w := (fifteen.K true (.d x y)).out
  let top := h.eval fun z => quote (.inl (.e true (.d z y) s))
  let mid := v.eval fun z => quote (d31 s (.inl z))
  let bot := w.eval fun z => quote (d31 s z)
  change (Prob.reciprocal 31).combine top
    ((Prob.reciprocal 30).combine top ((Prob.reciprocal 15).combine mid bot)) = _
  simp only [top,mid,bot,quote_e,quote_d,Dist.const,h,Series.post,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem t_upper (s : fifteen.S) : fill (.e false first s) =
    guardPost false 1 (afterT value15) := by
  change fill (.e false (.d (sevenOf 0) (sevenOf 2)) s) = _
  rw [guard_A,high_guard,fall _ (by decide),charge7]
  norm_num [guardPost,afterT,low7,Inventory.Lower.ThirtyOne.high7,value15,avgDir,value7,expose,known,regular,phi,
    high,low,pending]
  ring

theorem swapped (y : seven.S) (s : fifteen.S) :
    fill (.d (u15 (un d u) y) s) = fill (.d (u15 (sevenOf 3) y) s) := by
  have hx : Series.post child (un d u) = Series.post child (sevenOf 3) := by
    rw [s3,Series.postPair,Series.postPair,add_comm]
  have hy : follow (un d u) y = follow (sevenOf 3) y := by
    rw [s3,follow_un,follow_un]
    simp only [Prob.half,Prob.reciprocal,Prob.combine]
    push_cast
    ring
  have low_swap : ∀ z : seven.S ⊕ seven.Pending,
      charge (seven.returned (un d u) z) = charge (seven.returned (sevenOf 3) z) := by
    intro z
    cases z with
    | inl z =>
      change charge (u15 z (un d u)) = charge (u15 z (sevenOf 3))
      rw [charge_u,charge_u,child_swap]
    | inr p => rfl
  have hw : follow y (un d u) = follow y (sevenOf 3) :=
    congrArg (seven.low true y).out.eval (funext low_swap)
  simp only [fill_u,fill_d,respond,hx,hy,hw]

theorem t_lower (s : fifteen.S) :
    (fifteen.K false held).out.eval (fun z => fill (.d z s)) =
      post (afterT high15) (afterT low15) (charge s) := by
  let f := fun x => fill (.d x s)
  let h := (Prob.reciprocal 7).combine (f (node 0 2 true))
    ((Prob.reciprocal 3).combine (f (u15 (un d u) (sevenOf 2))) (f (node 2 2 true)))
  change Prob.half.combine h h = _
  have e : f (u15 (un d u) (sevenOf 2)) = f (node 3 2 true) :=
    swapped _ _
  rw [Paid.eqAvg]
  unfold h
  rw [e]
  simp (disch := decide) only [f,fill_node,afterT,post,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem t_rate (i j : ℕ) (ex : Bool) :
    (14/29)*(onT (node i j ex)).eval quote = firstT i j ex := by
  let o := node i j ex
  change (14/29)*(Prob.reciprocal 30).combine
    ((fifteen.J false held).out.eval (fun x => fill (.e false x o)))
    ((fifteen.K false held).out.eval (fun x => fill (.d x o))) = _
  rw [reaches_first,t_upper,t_lower]
  simp only [o,charge15,firstT,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem guard_mean (w : ℕ) (y : seven.S) (s : fifteen.S) :
    (seven.high true (sevenOf w)).out.eval (fun z => fill (.e true (.d z y) s)) =
      guardPost true (known w) (charge s) := by
  simp only [guard_B,Dist.add,Dist.mul,Dist.const]
  change (2/31)*Series.post (Series.post (guard true)) (sevenOf w) +
      (29/31)*charge s = _
  rw [high_twice,high_guard,guardPost,add_comm]

theorem post_mean (i j : ℕ) (ex : Bool) (a : i < 5) (b : j < 5) (p : Dist fifteen.S) :
    p.eval (fun z => fill (.d (node i j ex) z)) =
      post (high15 i j ex) (low15 i j ex) (p.eval charge) := by
  simp only [fill_node _ _ _ a b,post,div_eq_inv_mul,Dist.mul,Dist.add,Dist.const]

def uPrice (w o i j : ℕ) (ex : Bool) :=
  (14/30)*post (high15 i j ex) (low15 i j ex) (1+(low7 w + value7 o)/2) +
    (1/30)*post (high15 i j ex) (low15 i j ex) (Inventory.Lower.ThirtyOne.high7 w) +
    (15/(29*30))*guardPost true (known w) (value15 i j ex)

theorem u_rate (w o i j : ℕ) (ex : Bool) (h : w < 5) (a : i < 5) (b : j < 5) :
    (15/29)*(onU (.d (sevenOf w) (sevenOf o)) (node i j ex) true).eval quote =
      uPrice w o i j ex := by
  let p := node i j ex
  change (15/29)*(Prob.reciprocal 30).combine
    ((seven.high true (sevenOf w)).out.eval (fun z => fill (.e true (.d z (sevenOf o)) p)))
    ((Prob.reciprocal 15).combine
      ((Series.upper w o).eval (fun z => fill (.d p z)))
      ((Series.lower w o).eval (fun z => fill (.d p z)))) = _
  unfold p
  have hi : (Series.upper w o).eval charge = Inventory.Lower.ThirtyOne.high7 w := by
    simp only [Series.upper,Dist.map,charge_d]
    exact high_child w
  have lo' : (Series.lower w o).eval charge = 1+(low7 w + value7 o)/2 := by
    change follow (sevenOf w) (sevenOf o) = _
    rw [fall _ h,charge7]
  rw [guard_mean,charge15,post_mean _ _ _ a b,post_mean _ _ _ a b,hi,lo',uPrice]
  simp only [Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem known_next (i : ℕ) : nextKnown i = known i := by
  rcases i with _|(_|(_|(_|i))) <;> norm_num [nextKnown,known,doDelay]

theorem orient_rate (i j : ℕ) (a : i < 5) (b : j < 5) :
    (15/29)*(orientation i j).eval quote = firstU i j false := by
  unfold orientation
  dsimp only
  by_cases h : i = 2
  · subst i
    rw [ite_eq_left rfl]
    have e := u_rate 2 2 2 j false (by decide) (by decide) b
    simp only [firstU,known_next]
    exact e
  · have hdelay : doDelay i = (i == 3) := by simp [doDelay,h]
    rw [ite_eq_right h,← hdelay,Series.delay_eq]
    simp only [firstU,known_next,opened,h,beq_iff_eq,Bool.false_or,Bool.false_eq_true,ite_false]
    exact u_rate i j 2 2 false a (by decide) (by decide)

theorem skip_rate : (15/29)*(onU held (code 18) true).eval quote = firstU 3 3 true := by
  simp only [firstU,known_next]
  exact u_rate 2 2 3 3 true (by decide) (by decide) (by decide)

end
end HeapBounds.Truncation.Concrete.Boundary.Join

