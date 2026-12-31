import MSSC.PackRectangleCover
import MSSC.PackRoundPopulation

/-! The report is charged by its actual hit count. Counting a
partial tag has a fixed charge, independent of that count. -/
namespace MSSC.Edition2.Dense.Catalogue
open Pack Block Contraction

variable {m d r : Nat} {p : Sheet m d r} {v : Pattern p}
    (w : Catalogue v) (z : Binary.Zone) (t : Trial) (o : Output) (l : Leg)
    (emit : Bool) (e b : Nat)

structure Priced : Prop where
  exact : w.Exact
  keys : w.n = v.keys
  small : ∀ i, (w.rect i).right ≤ 2^(v.z.n+m*v.b)
  left : (total w.n fun i => ↑(w.rect i).left) = ↑(v.leftPrice z)
  right : (total w.n fun i => ↑(w.rect i).right) = ↑(v.rightPrice z)
  both : (total w.n fun i => ↑((w.rect i).left*(w.rect i).right)) = ↑(v.pairPrice z)

def bill := fee w.n fun i => (w.rect i).price t o l emit e b

theorem pairs_eq (h : w.Priced z) :
    v.sweep (fun _ _ _ => 1) = ↑(v.pairPrice z) := by
  rw [← w.sweep h.exact,← h.both]
  apply total_congr
  intro i
  rw [Rectangle.sum,total]
  simp only [total,Sort.Matching.ones,List.length_finRange]
  rw [Rounds.sum_const,List.length_finRange,Int.natCast_mul]

theorem expanded (h : w.Priced z) :
    (↑(w.bill t o l emit e b) : Int) = ↑(v.rightPrice z) +
    (if emit then ↑(v.leftPrice z*4^t.cs.length) +
        v.sweep (Rectangle.totalHits (v:=v) t emit e b)
      else 2*↑(v.leftPrice z*4^t.cs.length)) + ↑v.keys := by
  rw [bill,Sort.Matching.fee_eq_total]
  have price := total_congr (fun i => (w.rect i).cost t o l emit e b)
  have left : (total w.n fun i => ↑((w.rect i).left*4^t.cs.length)) =
      (↑(v.leftPrice z*4^t.cs.length):Int) := by
    simp only [Int.natCast_mul]
    rw [← h.left]
    exact accum_mul _ _ _
  rw [price,← total_add,h.right,← h.keys]
  cases emit
  · simp only [Bool.false_eq_true,↓reduceIte]
    rw [← left]
    simp only [total,mul_accum]
  · simp only [↓reduceIte]
    rw [← total_add,left,w.sweep h.exact]

theorem baseline (n x y j : Nat) :
    y + 2*(x*4^j) + n ≤ 4^(j+1)*(n+x+y+1) := by
  have p := Nat.pow_pos (n:=j) (show 0 < 4 by decide)
  have a := Nat.le_mul_of_pos_left n p
  have c := Nat.le_mul_of_pos_left y p
  rw [Nat.pow_succ',Nat.mul_comm x,Nat.mul_assoc 4]
  simp only [Nat.mul_add,Nat.mul_one]
  omega

theorem tally (h : w.Priced z) :
    w.bill t o l false e b ≤ v.scanCost z t.cs.length := by
  have a := w.expanded z t o l false e b h
  have cap := baseline v.keys (v.leftPrice z) (v.rightPrice z) t.cs.length
  simp only [Bool.false_eq_true,↓reduceIte] at a
  unfold Pattern.scanCost
  omega

theorem report (h : w.Priced z) {a : Nat}
    (hit : v.sweep (Rectangle.totalHits (v:=v) t true e b) ≤ ↑a) :
    w.bill t o l true e b ≤ v.scanCost z t.cs.length + a := by
  have x := w.expanded z t o l true e b h
  have cap := baseline v.keys (v.leftPrice z) (v.rightPrice z) t.cs.length
  simp only [↓reduceIte] at x
  unfold Pattern.scanCost
  omega

end MSSC.Edition2.Dense.Catalogue
