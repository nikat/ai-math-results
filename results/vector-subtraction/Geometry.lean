import Std

/-!
A single axis packages one boundary mark a, its parity e, the block k
and the residue t. Negative indices use block 0 and t = index. Their
mark is equivalent to zero since every cut is nonnegative.
-/
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 2000000

structure Axis where
  a : Int
  e : Int
  k : Int
  t : Int
deriving Repr, DecidableEq

def Axis.ok (L : Int) (x : Axis) : Prop :=
  1 ≤ x.a ∧ x.a ≤ L ∧ 0 ≤ x.e ∧ x.e ≤ 1 ∧ (x.a = 1 → x.e = 0) ∧
  0 ≤ x.k ∧ x.k ≤ 6 ∧ -10 ≤ x.t ∧ x.t < L ∧ (x.t < 0 → x.k = 0) ∧
  (x.k = 6 → x.t = 0)

def Axis.off (L : Int) (x : Axis) : Int := 2 * (L - x.a) + x.e
def Axis.idx (L : Int) (x : Axis) : Int := x.k * L + x.t
def sep (c g z : Int) : Prop := z ≤ c ∨ c + g ≤ z
def Axis.gap (c g : Int) (x : Axis) : Prop := sep c g x.a ∧ sep c g x.t
def up (c z : Int) := if z ≤ c then z else z + 2
-- Collapse [c,c+2] to c. On eligible marks this subtracts two exactly
-- to the right of c. It also transports cuts that lie inside the interval.
def dn (c z : Int) := min z (max c (z-2))
def Axis.lift (c : Int) (x : Axis) : Axis := ⟨up c x.a, x.e, x.k, up c x.t⟩
def Axis.drop (c : Int) (x : Axis) : Axis := ⟨dn c x.a, x.e, x.k, dn c x.t⟩
def Axis.prev (L : Int) (x : Axis) : Axis :=
  if x.t = 0 ∧ 0 < x.k then ⟨x.a,x.e,x.k-1,L-1⟩ else ⟨x.a,x.e,x.k,x.t-1⟩

variable {L c d : Int} {x y : Axis}

theorem Axis.bounds (hL : L ≥ 41) (hx : x.ok L) :
    0 ≤ x.off L ∧ x.off L ≤ 2*L-2 ∧ -10 ≤ x.idx L ∧ x.idx L ≤ 6*L ∧
    (x.k > 0 → x.idx L ≥ L) := by
  unfold ok at hx
  unfold off idx
  have h := Int.mul_nonneg hx.2.2.2.2.2.1 (show 0 ≤ L by omega)
  have h' : x.k < 6 → x.k * L ≤ 5*L := fun k =>
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h6 : x.k = 6 → x.k * L = 6*L := fun k => by rw [k]
  have h'' : 1 ≤ x.k → L ≤ x.k * L := by
    intro hk
    simpa using Int.mul_le_mul_of_nonneg_right hk (show 0 ≤ L by omega)
  omega

theorem Axis.lift_ok (hx : x.ok L) (hc : 0 ≤ c) (hg : x.gap c 7) :
    (x.lift c).ok (L+2) := by
  simp only [ok, gap, sep, lift, up] at *
  (repeat' split) <;> omega

-- The same cut interchanges free lengths seven and nine.
theorem Axis.drop_ok (hx : x.ok L) (hd : 0 ≤ d) (hg : x.gap d 9) (hdL : d+9 ≤ L) :
    (x.drop d).ok (L-2) ∧ (x.drop d).gap d 7 ∧ (x.drop d).lift d = x := by
  cases x
  simp only [ok, gap, sep, drop, lift, dn, up, mk.injEq, true_and, and_true, and_self] at *
  (repeat' split) <;> omega

theorem Axis.lift_gap (hg : x.gap c 7) :
    (x.lift c).gap c 9 ∧ (x.lift c).drop c = x := by
  cases x
  simp only [gap, sep, lift, drop, up, dn, mk.injEq, true_and, and_true, and_self] at *
  (repeat' split) <;> omega

theorem Axis.idx_drop (hx : x.ok L) (d : Int) : (x.drop d).idx (L-2) ≤ x.idx L := by
  have hk := hx.2.2.2.2.2.1
  simp only [idx, drop, Int.mul_sub, dn]
  omega

-- Negative indices have no block contribution.
theorem Axis.ok.signed (hx : x.ok L) : 0 ≤ x.t ∨ x.idx L = x.t := by
  by_cases h : 0 ≤ x.t
  · exact .inl h
  · right
    simp [idx, hx.2.2.2.2.2.2.2.2.2.1 (by omega)]

theorem can_prev (hx : x.ok L) (hL : L ≥ 41)
    (h : -10 < x.idx L) : (x.prev L).ok L := by
  have ht := hx.signed
  unfold Axis.prev
  split <;> simp only [Axis.ok] at * <;> omega

-- The new mark at a positive block boundary is L-1. At index zero
-- the signed residue becomes -1, which stays left of every cut.
theorem Axis.prev_drop (hc : 0 ≤ c) (he : c+10 ≤ L) (hg : x.gap c 9) (hr : sep c 10 x.t) :
    (x.prev L).gap c 9 ∧ (x.prev L).drop c = (x.drop c).prev (L-2) := by
  unfold gap sep at hg
  unfold sep at hr
  have hz : dn c x.t = 0 ↔ x.t = 0 := by unfold dn; omega
  simp only [prev, drop, hz]
  split <;> simp only [gap, sep, dn, mk.injEq, true_and, and_true, and_self] <;> omega

theorem Axis.prev_coord (L : Int) (x : Axis) :
    (x.prev L).off L = x.off L ∧ (x.prev L).idx L = x.idx L-1 := by
  unfold prev
  split <;> simp only [off,idx,Int.sub_mul,Int.one_mul,Int.reduceSub,and_self,true_and] <;> omega

theorem Axis.gap.nine {g : Int} (hg : x.gap c g) (hle : 9 ≤ g := by decide) :
    x.gap c 9 := by
  simp only [gap,sep] at *
  omega

theorem Axis.idx_sign (hL : L ≥ 41) (hx : x.ok L) (hc : 0 ≤ c) :
    (x.idx L ≤ 0 ∧ (x.lift c).idx (L+2) = x.idx L) ∨
    (0 < x.idx L ∧ 0 < (x.lift c).idx (L+2)) := by
  have block := (Axis.bounds hL hx).2.2.2.2
  have hk := hx.2.2.2.2.2.1
  have low := Int.mul_nonneg hk (show 0 ≤ L by omega)
  simp only [idx,lift,Int.mul_add,up] at block ⊢
  split <;> omega

-- Only one coordinate can be near the boundary. Its sign depends on a
-- distance between marks and a correction of at most eleven.
theorem near_bound (hL : L ≥ 41) (hx : x.ok L) (hc : 0 ≤ c) (he : c+7 ≤ L)
    (hg : x.gap c 7) (hi : 0 ≤ x.idx L) (n : Int) (hn : -10 ≤ n) (hn' : n ≤ 0) :
    (0 ≤ x.off L + 2*x.idx L + (2*L-1)*n ↔
     0 ≤ (x.lift c).off (L+2) + 2*(x.lift c).idx (L+2) + (2*(L+2)-1)*n) := by
  have ht : 0 ≤ x.t := by have := hx.signed; omega
  let k := x.k + 1 + n
  have aux : (0 ≤ 2*(k*L + x.t - x.a) + x.e - n ↔
      0 ≤ 2*(k*(L+2) + up c x.t - up c x.a) + x.e - n) := by
    have hl : 0 ≤ L := by omega
    have hk1 : k ≤ -2 → k*L ≤ (-2)*L := fun h => Int.mul_le_mul_of_nonneg_right h hl
    have hk2 : 1 ≤ k → L ≤ k*L := fun h => by simpa using Int.mul_le_mul_of_nonneg_right h hl
    have hk3 : k = -1 → k*L = -L := by intro h; rw [h]; simp
    have hk4 : k = 0 → k*L = 0 := by intro h; rw [h]; simp
    simp only [Axis.ok, Axis.gap, sep] at hx hg
    rw [Int.mul_add]
    unfold up
    (repeat' split) <;> omega
  dsimp [k] at aux
  simp only [Axis.off, Axis.idx, Axis.lift, Int.add_mul, Int.one_mul, Int.mul_add,
    Int.sub_mul, Int.mul_one, Int.mul_comm L n, Int.mul_assoc] at aux ⊢
  omega

def coord (L : Int) (x y : Axis) := x.off L + 2*x.idx L + (2*L-1)*y.idx L

theorem far_bound (hL : L ≥ 41) (hx : x.ok L) (hy : 0 < y.idx L) :
    0 ≤ coord L x y := by
  have b := Axis.bounds hL hx
  have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ y.idx L by omega) (show 0 ≤ 2*L-1 by omega)
  simp only [Int.mul_one] at h
  unfold coord
  omega

def legal (L : Int) (x y : Axis) : Prop := 0 ≤ coord L x y ∧ 0 ≤ coord L y x

theorem bad (hL : L ≥ 41) (hx : x.ok L) (hi : x.idx L ≤ 0) (hj : y.idx L < 0) :
    ¬ 0 ≤ coord L x y := by
  have h := Int.mul_le_mul_of_nonneg_left (show y.idx L ≤ -1 by omega) (show 0 ≤ 2*L-1 by omega)
  have b := Axis.bounds hL hx
  simp only [Int.mul_neg,Int.mul_one] at h
  unfold coord
  omega

theorem legal_lift (hL : L ≥ 41) (hx : x.ok L) (hy : y.ok L) (hc : 0 ≤ c) (he : c+7 ≤ L)
    (gx : x.gap c 7) (gy : y.gap c 7) :
    (legal L x y ↔ legal (L+2) (x.lift c) (y.lift c)) := by
  -- For each coordinate its sign test agrees, or the other coordinate
  -- is negative in both records. Apply this with the two axes exchanged.
  have check {x y : Axis} (hx : x.ok L) (hy : y.ok L) (gx : x.gap c 7) (gy : y.gap c 7) :
      (0 ≤ coord L x y ↔ 0 ≤ coord (L+2) (x.lift c) (y.lift c)) ∨
      (¬ 0 ≤ coord L y x) ∧ (¬ 0 ≤ coord (L+2) (y.lift c) (x.lift c)) := by
    rcases Axis.idx_sign hL hy hc with h|h
    · by_cases hi : 0 ≤ x.idx L
      · left
        unfold coord
        rw [h.2]
        exact near_bound hL hx hc he gx hi _ (Axis.bounds hL hy).2.2.1 h.1
      · have := Axis.idx_sign hL hx hc
        exact .inr ⟨bad hL hy h.1 (by omega),bad (by omega) (Axis.lift_ok hy hc gy)
          (by omega) (by omega)⟩
    · exact .inl (iff_of_true (far_bound hL hx h.1)
        (far_bound (by omega) (Axis.lift_ok hx hc gx) h.2))
  have a := check hx hy gx gy
  have b := check hy hx gy gx
  unfold legal
  omega
end Grundy
