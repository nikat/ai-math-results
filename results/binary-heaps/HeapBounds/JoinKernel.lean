import HeapBounds.Paid31
import HeapBounds.ScoreHeldU

/-!
# Ordinary and guarded charges on 31-key blocks

A price is the mean of the two ordinary visit costs with slot
weights 1/63 and 62/63. The vacant call has this price after the
root comparison. A directed fifteen contributes a single seven.
An unexposed fifteen contributes their mean plus one comparison.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Join
open Inventory.Lower.ThirtyOne
open Marginal (di un s0 s1 s2 s3 s4)
open Series (d15 u15 d31 u31 node)
open Paid (H L)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def hi (x : thirtyOne.S) := (thirtyOne.high true x).fee
def lo (x : thirtyOne.S) := (thirtyOne.low true x).fee
def quote (x : thirtyOne.S) := price (hi x) (lo x)
def charge (x : fifteen.S) := quote (d31 x (code 0))
def child (x : seven.S) := phi (H true x) (L true x)
def guard (b : Bool) (x : seven.S) :=
  quote (.inl (.e b (.d x (sevenOf 2)) (code 0)))

theorem direct_fee (x y : thirtyOne.S) :
    (unsealed.vacant true (.d x y)).fee = quote x := by
  change (Prob.reciprocal 63).combine (hi x) (lo x) = _
  simp only [Prob.combine,Prob.reciprocal,quote,price]
  push_cast
  ring

theorem quote_d (x y : fifteen.S) : quote (d31 x y) = charge x := rfl

theorem quote_u (x y : fifteen.S) : quote (u31 x y) =
    1+(charge x+charge y)/2 := by
  let a (t : fifteen.S) := (fifteen.high true t).fee
  let b (t : fifteen.S) := (fifteen.low true t).fee
  let t (z : fifteen.S) := (Prob.reciprocal 31).combine (a z+(1:ℕ)) (b z)
  have e (z : fifteen.S) : charge z = price (a z+(1:ℕ)) (t z) := rfl
  change price (Prob.half.combine (a x+(2:ℕ)) (a y+(2:ℕ)))
    (Prob.half.combine (t x) (t y)+(1:ℕ)) = _
  rw [e,e]
  simp only [price,Prob.half,Prob.reciprocal,Prob.combine]
  push_cast
  ring

theorem charge_d (x y : seven.S) : charge (d15 x y) = child x := by
  let h := H true x
  let l := L true x
  change price (h+(1:ℕ)+(1:ℕ))
    ((Prob.reciprocal 31).combine (h+(1:ℕ)+(1:ℕ))
      ((Prob.reciprocal 15).combine (h+(1:ℕ)) l)) = phi h l
  simp only [Prob.combine,Prob.reciprocal,phi,price]
  push_cast
  ring

theorem charge_u (x y : seven.S) :
    charge (u15 x y) = 1+(child x+child y)/2 := by
  let h := Prob.half.combine (H true x+(2:ℕ)) (H true y+(2:ℕ)) + (1:ℕ)
  let k (z : seven.S) := (Prob.reciprocal 15).combine (H true z+(1:ℕ)) (L true z)
  change price h ((Prob.reciprocal 31).combine h
    (Prob.half.combine (k x) (k y)+(1:ℕ))) = _
  simp only [child,phi,price,h,k,Prob.combine,Prob.half,Prob.reciprocal]
  push_cast
  ring

theorem charge7 (i : ℕ) : child (sevenOf i) = value7 i := by
  rw [child,(Paid.visit7 _ _).1,(Paid.visit7 _ _).2]
  rfl

theorem charge15 (i j : ℕ) (ex : Bool) : charge (node i j ex) = value15 i j ex := by
  cases ex <;> simp [node,charge_d,charge_u,charge7,value15,avgDir]

theorem child_d (y : triple.S) : child (di d y) = regular 0 1 := by
  have h : child (di d y) = child (sevenOf 0) := rfl
  rw [h,charge7]
  rfl

theorem child_u (y : triple.S) : child (di u y) = regular 0 0 := by
  change phi (H true (triple.dir u y)) (L true (triple.dir u y)) = _
  rw [(Paid.directed7 _ _ _).1,(Paid.directed7 _ _ _).2,Paid.triPaid,
    (Paid.tri _).2.2.1,(Paid.tri _).2.2.2]
  norm_num [regular,high,low,Prob.combine,Prob.reciprocal]

theorem child_swap : child (un d u) = child (sevenOf 3) := by
  change phi (H true (triple.unknown d u)) (L true (triple.unknown d u)) =
    phi (H true (triple.unknown u d)) (L true (triple.unknown u d))
  rw [(Paid.unknown7 _ _ _).1,(Paid.unknown7 _ _ _).2,
    (Paid.unknown7 _ _ _).1,(Paid.unknown7 _ _ _).2]
  simp only [phi,Prob.half,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem child_q (p : triple.Pending) (y : triple.S) :
    child (.inr (.q p y)) = pending := by
  let h := (0:ℝ)+(2:ℕ)+(1:ℕ)
  let c := (Prob.reciprocal 3).combine (0+(1:ℕ)) (0+(1:ℕ))
  change phi h (Prob.half.combine c c + (1+(Prob.reciprocal 6).val)) = _
  rw [Paid.eqAvg]
  norm_num [h,c,Prob.combine,Prob.reciprocal,pending]

theorem hi_e (b : Bool) (x y : seven.S) (s : fifteen.S) :
    hi (.inl (.e b (.d x y) s)) = H true x + 2 + if b then 1 else 0 := by
  cases b
  · change H true x + (1:ℕ) + (1:ℕ) = _
    norm_num
    ring
  · change H true x + (2:ℕ) + (1:ℕ) = _
    norm_num

theorem quote_e (b : Bool) (x y : seven.S) (s : fifteen.S) :
    quote (.inl (.e b (.d x y) s)) = guard b x := by
  cases b <;> rfl

theorem guard_eq (b : Bool) (x : seven.S) :
    guard b x = price (H true x+2+if b then 1 else 0) (Paid.guard b x+1/31) := by
  have e : lo (.inl (.e b (.d x (sevenOf 2)) (code 0))) = Paid.guard b x+1/31 := by
    let a := (thirtyOne.J true (.e b (.d x (sevenOf 2)) (code 0))).fee
    let c := (thirtyOne.K true (.e b (.d x (sevenOf 2)) (code 0))).fee
    change (Prob.reciprocal 31).combine (a+(1:ℕ)) c =
      (Prob.reciprocal 31).combine a c + 1/31
    simp only [Prob.combine,Prob.reciprocal]
    push_cast
    ring
  rw [guard,quote,hi_e,e]

theorem guard_d (b : Bool) (y : triple.S) : guard b (di d y) = guardValue b 1 := by
  have e : H true (di d y) = high 0 1 true := (Paid.visit7 true 0).1
  have f : Paid.guard b (di d y) = guarded b 1 := Paid.gD b y
  rw [guard_eq,e,f,guardValue]

theorem guard_u (b : Bool) (y : triple.S) : guard b (di u y) = guardValue b 0 := by
  have e : H true (di u y) = high 0 0 true := by
    change H true (triple.dir u y) = _
    rw [(Paid.directed7 _ _ _).1,(Paid.tri _).2.2.1]
    norm_num [high]
  have f : Paid.guard b (di u y) = guarded b 0 := Paid.gU b y
  rw [guard_eq,e,f,guardValue]

end
end HeapBounds.Truncation.Concrete.Boundary.Join

