import HeapBounds.ScoreSeven

/-!
# Signed and ordinary score observations on a fifteen

The high observation keeps only winners with no exposed right
prefix. On an ordinary low visit the two sevens are exchangeable
for the next selection, even when their states are correlated.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Series
open Inventory.Lower.ThirtyOne
open Marginal (di un s0 s1 s2 s3 s4)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def node (i j : ℕ) (ex : Bool) : fifteen.S :=
  if ex then u15 (sevenOf i) (sevenOf j) else d15 (sevenOf i) (sevenOf j)

variable (q : ℝ)

theorem stay (i j : ℕ) (ex : Bool) :
    s15 q (node i j ex) = Score.stay q i j ex := by
  cases ex <;> simp [node,s15_d,s15_u,mark_eq,Score.stay]

theorem visit (i j : ℕ) (ex : Bool) :
    v15 q (node i j ex) = Score.visit q i j ex := by
  cases ex <;> simp only [node,Bool.false_eq_true,ite_false,ite_true,v15_u,
    v15_d,mark_eq,once_eq,Score.visit,Score.pick]
  ring

theorem visit_ret (y : seven.S) (z : seven.S ⊕ seven.Pending) :
    v15 q (seven.returned y z) =
      (14/15)*(lift (v7 q) z*s7 q y + lift (s7 q) z*v7 q y)/2 := by
  cases z with
  | inl x =>
    change v15 q (u15 x y) = _
    rw [v15_u,v15_d,v15_d,lift,lift]
    ring
  | inr g =>
    change v15 q (.inr (.q g y)) = _
    rw [v15_q]
    simp [lift]

def reached (x y : seven.S) :=
  (seven.high true x).out.eval fun z => v15 q (d15 z y)

def below (x y : seven.S) :=
  (seven.low true x).out.eval fun z => v15 q (seven.returned y z)

def still (x y : seven.S) :=
  (seven.high true x).out.eval fun z => kept q (d15 z y)

theorem reached_eq (i j : ℕ) : reached q (sevenOf i) (sevenOf j) =
    (14/15)*(Score.once q i * Score.mark q j) := by
  simp only [reached,v15_d,Dist.mul,Dist.scale_right,mark_eq]
  rw [← post_eq]
  rfl

theorem kept_d (x y : seven.S) :
    kept q (d15 x y) = (14/15)*(remain7 q x*s7 q y) := by
  change (if r7 x then (0:ℝ) else 1)*v15 q (d15 x y) = _
  rw [v15_d]
  cases h : r7 x <;> simp [remain7,h]

theorem still_eq (i j : ℕ) : still q (sevenOf i) (sevenOf j) =
    (14/15)*((6/7)*Score.byLeaf i 0 0 (q^3) q * Score.mark q j) := by
  simp only [still,kept_d,Dist.mul,Dist.scale_right,mark_eq]
  rw [← post_remain]
  rfl

theorem below_formula (x y : seven.S) :
    below q x y = (14/15)*(two q x * s7 q y + v7 q x*v7 q y)/2 := by
  have h (z : seven.S ⊕ seven.Pending) := visit_ret q y z
  simp only [below,h,div_eq_inv_mul,Dist.mul,Dist.add,Dist.scale_right,two,v7]

theorem reached_formula (x y : seven.S) :
    reached q x y = (14/15)*(post (v7 q) x*s7 q y) := by
  simp only [reached,v15_d,Dist.mul,Dist.scale_right,post]

theorem still_formula (x y : seven.S) :
    still q x y = (14/15)*(post (remain7 q) x*s7 q y) := by
  simp only [still,kept_d,Dist.mul,Dist.scale_right,post]

theorem below_eq (i j : ℕ) :
    below q (sevenOf i) (sevenOf j) = Score.fromLow q i j := by
  rw [below_formula,twice_eq,mark_eq,once_eq,once_eq,Score.fromLow]

theorem again_d (x y : seven.S) : again q (d15 x y) =
    (Prob.reciprocal 15).combine (reached q x y) (below q x y) := rfl

theorem again_u (x y : seven.S) : again q (u15 x y) =
    Prob.half.combine (again q (d15 x y)) (again q (d15 y x)) := rfl

theorem surviving_d (x y : seven.S) : surviving q (d15 x y) = still q x y := rfl

theorem surviving_u (x y : seven.S) : surviving q (u15 x y) =
    Prob.half.combine (still q x y) (still q y x) := rfl

theorem revisit (i j : ℕ) (ex : Bool) :
    again q (node i j ex) = Score.revisit q i j ex := by
  cases ex <;>
    simp only [node,Bool.false_eq_true,ite_false,ite_true,again_u,again_d,
      reached_eq,below_eq,Score.revisit,Score.pick,Prob.combine,Prob.half,Prob.reciprocal] <;>
    push_cast <;> ring

theorem remain (i j : ℕ) (ex : Bool) :
    surviving q (node i j ex) = Score.remain q i j ex := by
  cases ex <;>
    simp only [node,Bool.false_eq_true,ite_false,ite_true,surviving_u,surviving_d,
      still_eq,Score.remain,Score.pick,Prob.combine,Prob.half,Prob.reciprocal]
  push_cast
  ring

theorem fill_node (later : Bool) (i j : ℕ) (ex : Bool) (y : fifteen.S) :
    fill q later (.d (node i j ex) y) =
      Score.plainPair q later i j ex (s15 q y) (v15 q y) := by
  rw [ordinary,visit,revisit,remain,Score.plainPair]

end
end HeapBounds.Truncation.Concrete.Boundary.Series

