import HeapBounds.JoinKernel

/-!
# Ordinary join after a visit to the selected seven

The high call preserves the winner's triple. A low return from a
known triple is split into two ordinary seven-key states. A low
return from an unmarked triple creates the pending state instead.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Join
open Inventory.Lower.ThirtyOne
open Marginal (di un s0 s1 s2 s3 s4)
open Series (d15 u15 d31 u31 node)
open Paid (H L)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def follow (x y : seven.S) :=
  (seven.low true x).out.eval fun z => charge (seven.returned y z)

theorem high_child (i : ℕ) : Series.post child (sevenOf i) = Inventory.Lower.ThirtyOne.high7 i := by
  rcases i with _|(_|(_|(_|i))) <;>
    (first | rw [s0] | rw [s1] | rw [s2] | rw [s3] | rw [s4]) <;>
    simp only [Series.postD,Series.postPair,child_d,child_u] <;>
    norm_num [Inventory.Lower.ThirtyOne.high7,known,regular,phi,high,low]

theorem high_guard (b : Bool) (i : ℕ) :
    Series.post (guard b) (sevenOf i) = guardValue b (known i) := by
  rcases i with _|(_|(_|(_|i))) <;>
    (first | rw [s0] | rw [s1] | rw [s2] | rw [s3] | rw [s4]) <;>
    simp only [Series.postD,Series.postPair,guard_d,guard_u] <;>
    cases b <;> norm_num [known,guardValue,price,guarded,high,low]

theorem high_twice (f : seven.S → ℝ) (i : ℕ) :
    Series.post (Series.post f) (sevenOf i) = Series.post f (sevenOf i) := by
  rcases i with _|(_|(_|(_|i))) <;>
    (first | rw [s0] | rw [s1] | rw [s2] | rw [s3] | rw [s4]) <;>
    simp only [Series.postD,Series.postPair]

theorem follow_D (x : triple.S) (z : seven.S) :
    follow (di d x) z =
      (Prob.reciprocal 7).combine (charge (u15 (di d x) z))
        ((Prob.reciprocal 3).combine (charge (u15 (un d x) z)) (charge (u15 (un u x) z))) :=
  rfl

theorem follow_U (x : triple.S) (z : seven.S) :
    follow (di u x) z =
      (Prob.reciprocal 7).combine (charge (u15 (di u x) z))
        (charge (u15 (.inr (.q () x)) z)) := rfl

theorem follow_un (x y : triple.S) (z : seven.S) :
    follow (un x y) z = Prob.half.combine (follow (di x y) z) (follow (di y x) z) :=
  rfl

theorem fall (i : ℕ) (h : i < 5) (z : seven.S) :
    follow (sevenOf i) z = 1+(low7 i+child z)/2 := by
  have wait (x : triple.S) : child (.inr (.q () x)) = pending := child_q () x
  have dd : child (un d d) = value7 4 := charge7 4
  have ud : child (un u d) = value7 3 := charge7 3
  have du : child (un d u) = value7 3 := child_swap.trans (charge7 3)
  have uu : child (un u u) = value7 2 := charge7 2
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  have four : sevenOf 4 = un d d := rfl
  rcases e with rfl|rfl|rfl|rfl|rfl <;>
    simp only [s0,s1,s2,s3,four,follow_un,follow_D,follow_U,charge_u,wait,child_d,
      child_u,dd,ud,du,uu] <;>
    norm_num [low7,value7,known,Inventory.Lower.ThirtyOne.high7,pending,expose,regular,phi,high,low,
      Prob.half,Prob.combine,Prob.reciprocal] <;> ring

def respond (x y : seven.S) :=
  (Prob.reciprocal 15).combine (Series.post child x) (follow x y)

theorem respond_eq (i j : ℕ) (h : i < 5) :
    respond (sevenOf i) (sevenOf j) = lowDir i j := by
  rw [respond,high_child,fall _ h,charge7,lowDir]
  simp only [Prob.reciprocal,Prob.combine]
  push_cast
  ring

def fill (s : fifteen.Directed) := (fill31 s).eval quote

theorem fill_d (x y : seven.S) (o : fifteen.S) :
    fill (.d (d15 x y) o) = post (Series.post child x) (respond x y) (charge o) := by
  let h := (seven.high true x).out
  let l := (seven.low true x).out
  change (Prob.reciprocal 31).combine
    (h.eval fun z => quote (d31 (d15 z y) o))
    ((Prob.reciprocal 15).combine
      (h.eval fun z => quote (u31 (d15 z y) o))
      (l.eval fun z => quote (u31 (seven.returned y z) o))) = _
  have hret (z : seven.S ⊕ seven.Pending) := quote_u (seven.returned y z) o
  simp only [hret,quote_d,quote_u,charge_d,div_eq_inv_mul,Dist.mul,Dist.add,Dist.const]
  simp only [h,l,post,respond,follow,Series.post,Prob.reciprocal,Prob.combine]
  push_cast
  ring

theorem fill_u (x y : seven.S) (o : fifteen.S) :
    fill (.d (u15 x y) o) =
    (fill (.d (d15 x y) o) + fill (.d (d15 y x) o))/2 := by
  let a (t : fifteen.S) :=
    (fifteen.high true t).out.eval (fun z => quote (d31 z o))
  let b (t : fifteen.S) :=
    (fifteen.low true t).out.eval (fun z => quote (fifteen.returned o z))
  let p := Prob.reciprocal 31
  let c := d15 x y
  let e := d15 y x
  change p.combine (Prob.half.combine (a c) (a e)) (Prob.half.combine (b c) (b e)) =
    (p.combine (a c) (b c)+p.combine (a e) (b e))/2
  simp only [Prob.half,Prob.reciprocal,Prob.combine]
  push_cast
  ring

theorem fill_node (i j : ℕ) (ex : Bool) (hi : i < 5) (hj : j < 5) (o : fifteen.S) :
    fill (.d (node i j ex) o) = post (high15 i j ex) (low15 i j ex) (charge o) := by
  cases ex
  · change fill (.d (d15 (sevenOf i) (sevenOf j)) o) = _
    rw [fill_d,high_child,respond_eq _ _ hi]
    rfl
  · change fill (.d (u15 (sevenOf i) (sevenOf j)) o) = _
    rw [fill_u,fill_d,fill_d,high_child,high_child,respond_eq _ _ hi,respond_eq _ _ hj]
    simp only [high15,avgDir,low15,ite_true,post]
    ring

end
end HeapBounds.Truncation.Concrete.Boundary.Join

