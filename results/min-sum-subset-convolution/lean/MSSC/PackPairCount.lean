import MSSC.PackCyclic
import MSSC.PackJoinRead

/-! Charge a rectangular family with variable row lengths to
the actual accepted mask pairs by an explicit left inverse. -/
namespace MSSC.Edition2.Masks
open Mask RAM.Flow.Butterfly Binary.Site Rows

def point (x y : Nat) := if x=y then 1 else 0

theorem point_sum (x n : Nat) : nsum (point x) n = if x<n then 1 else 0 := by
  induction n with
  | zero => simp [nsum]
  | succ n ih =>
    rw [nsum,ih,point]
    split <;> split <;> split <;> omega

def indicator (n : Nat) (g : Addr n → Addr n → Bool) (x y : Nat) :=
  if g (unravel n x) (unravel n y) then 1 else 0

theorem pairs_cast (n : Nat) (g : Addr n → Addr n → Bool) :
    (↑(nsum (fun x => nsum (indicator n g x) (2^n)) (2^n)) : Int) = pairs g := by
  simp only [nsum_cast,indicator,apply_ite Nat.cast,Int.natCast_one,Int.natCast_zero,
    pairs]
  have p (x : Addr n) := tally_eq n (fun y => if g x y then 1 else 0)
  simp only [p]
  exact tally_eq n (fun x => addressSum n (fun y => if g x y then 1 else 0))

theorem weighted_point (f : Nat → Nat) (x n : Nat) :
    nsum (fun j => point x j * f j) n = if x<n then f x else 0 := by
  induction n with
  | zero => simp [nsum]
  | succ n ih =>
    rw [nsum,ih,point]
    by_cases e : x=n
    · simp [e]
    · rw [ite_eq_right e,Nat.zero_mul]
      split <;> split <;> omega

theorem exchange (k n : Nat) (r : Nat → Nat) (f : Nat → Nat → Nat → Nat) :
    nsum (fun x => nsum (fun i => nsum (fun j => f x i j) (r i)) k) n =
    nsum (fun i => nsum (fun j => nsum (fun x => f x i j) n) (r i)) k := by
  rw [sum_swap]
  exact nsum_congr fun i _ => sum_swap _ _ _

variable {n k : Nat} {r : Nat → Nat} {g : Addr n → Addr n → Bool}

theorem charge_pairs (f : Nat → Nat → Nat × Nat) (back : Nat → Nat → Nat × Nat)
    (ok : ∀ i, i < k → ∀ j, j < r i →
       let x := (f i j).1
       let y := (f i j).2
       x < 2^n ∧ y < 2^n ∧ g (unravel n x) (unravel n y) = true ∧ back x y = (i,j)) :
    (↑(nsum r k) : Int) ≤ pairs g := by
  let u := fun x y i j => point (f i j).1 x * point (f i j).2 y
  have bound (x y : Nat) :
      nsum (fun i => nsum (u x y i) (r i)) k ≤ indicator n g x y := by
    have h : nsum (fun i => nsum (u x y i) (r i)) k ≤
        nsum (fun i => point (back x y).1 i * indicator n g x y) k := by
      apply Rows.sum_mono
      intro i hi
      let c := point (back x y).1 i * indicator n g x y
      suffices nsum (u x y i) (r i) ≤ nsum (fun j => point (back x y).2 j * c) (r i) by
        rw [weighted_point] at this
        split at this
        · exact this
        · omega
      apply Rows.sum_mono
      intro j hj
      obtain ⟨_,_,a,b⟩ := ok i hi j hj
      by_cases e : (f i j).1 = x
      · by_cases d : (f i j).2 = y
        · subst x;subst y
          simp [c,u,point,indicator,b,a]
        · simp [u,point,d]
      · simp [u,point,e]
    rw [weighted_point] at h
    split at h <;> omega
  have le := Rows.sum_mono (n:=2^n) fun x _ => Rows.sum_mono (n:=2^n) fun y _ => bound x y
  have a (x : Nat) := exchange k (2^n) r (u x)
  simp only [a] at le
  rw [exchange] at le
  have eq : nsum (fun i => nsum (fun j =>
       nsum (fun x => nsum (fun y => u x y i j) (2^n)) (2^n)) (r i)) k = nsum r k := by
    apply nsum_congr
    intro i hi
    refine Eq.trans ?_ ((sum_const 1 (r i)).trans (Nat.mul_one _))
    apply nsum_congr
    intro j hj
    obtain ⟨x,y,_⟩ := ok i hi j hj
    simp only [u,sum_mul,point_sum,ite_eq_left y,Nat.mul_one,ite_eq_left x]
  rw [eq] at le
  rw [← pairs_cast]
  exact Int.ofNat_le.mpr le

end MSSC.Edition2.Masks
