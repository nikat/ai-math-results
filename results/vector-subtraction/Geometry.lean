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
  0 ≤ x.k ∧ x.k ≤ 5 ∧ -10 ≤ x.t ∧ x.t < L ∧ (x.t < 0 → x.k = 0)

def Axis.off (L : Int) (x : Axis) : Int := 2 * (L - x.a) + x.e
def Axis.idx (L : Int) (x : Axis) : Int := x.k * L + x.t
def sep (c g z : Int) : Prop := z ≤ c ∨ c + g ≤ z
def Axis.gap (c g : Int) (x : Axis) : Prop := sep c g x.a ∧ sep c g x.t
def up (c z : Int) := if z ≤ c then z else z + 2
def dn (c z : Int) := if z ≤ c then z else z - 2
def Axis.lift (c : Int) (x : Axis) : Axis := ⟨up c x.a, x.e, x.k, up c x.t⟩
def Axis.drop (c : Int) (x : Axis) : Axis := ⟨dn c x.a, x.e, x.k, dn c x.t⟩
def Axis.prev (L : Int) (x : Axis) : Axis :=
  if x.t = 0 ∧ 0 < x.k then ⟨x.a,x.e,x.k-1,L-1⟩ else ⟨x.a,x.e,x.k,x.t-1⟩

variable {L c d : Int} {x y : Axis}

theorem Axis.bounds (hL : L ≥ 49) (hx : x.ok L) :
    0 ≤ x.off L ∧ x.off L ≤ 2*L-2 ∧ -10 ≤ x.idx L ∧ x.idx L < 6*L ∧
    (x.k > 0 → x.idx L ≥ L) := by
  unfold ok at hx
  unfold off idx
  have h := Int.mul_le_mul_of_nonneg_right hx.2.2.2.2.2.1 (show 0 ≤ L by omega)
  have h' := Int.mul_le_mul_of_nonneg_right hx.2.2.2.2.2.2.1 (show 0 ≤ L by omega)
  have h'' : 1 ≤ x.k → L ≤ x.k * L := by
    intro hk
    simpa using Int.mul_le_mul_of_nonneg_right hk (show 0 ≤ L by omega)
  simp only [Int.zero_mul, Int.reduceMul] at h h'
  omega

theorem Axis.lift_ok (hx : x.ok L) (hc : 0 ≤ c) (hg : x.gap c 7) :
    (x.lift c).ok (L+2) := by
  simp only [ok, gap, sep, lift, up] at *
  (repeat' split) <;> omega

theorem Axis.drop_ok (hx : x.ok L) (hd : 0 ≤ d) (hg : x.gap d 10) (hdL : d+10 ≤ L) :
    (x.drop d).ok (L-2) ∧ (x.drop d).gap d 7 ∧ (x.drop d).lift d = x := by
  cases x
  simp only [ok, gap, sep, drop, lift, dn, up, mk.injEq, true_and, and_true, and_self] at *
  (repeat' split) <;> omega

theorem Axis.before (hx : x.ok L) (hL : L ≥ 49) (hc : 0 ≤ c) (he : c+8 ≤ L)
    (hg : x.gap c 8) (hi : -10 < x.idx L) :
    (x.prev L).ok L ∧ (x.prev L).gap c 7 ∧
    (x.prev L).lift c = (x.lift c).prev (L+2) := by
  have h0 : -10 < x.t := by
    by_cases H : x.t < 0
    · simp [idx, hx.2.2.2.2.2.2.2.2.2 H] at hi
      exact hi
    · omega
  simp only [ok, gap, sep] at hx hg
  by_cases H : x.t = 0 ∧ 0 < x.k
  · have Hz : up c x.t = 0 := by simp [up,H.1,hc]
    simp only [prev, lift,H,if_true, Hz, H.2, and_self, ok,gap,sep,mk.injEq, true_and, and_true]
    simp only [up, if_pos hc, if_true, mk.injEq,true_and,and_true]
    (repeat' split) <;> omega
  · have Hz : ¬ (up c x.t = 0 ∧ 0 < x.k) := by unfold up; split <;> omega
    simp only [prev, lift,if_neg H,if_neg Hz,ok,gap,sep,mk.injEq,true_and,and_true]
    simp only [up]
    (repeat' split) <;> omega

theorem Axis.prev_coord (L : Int) (x : Axis) :
    (x.prev L).off L = x.off L ∧ (x.prev L).idx L = x.idx L-1 := by
  unfold prev
  split <;> simp only [off,idx,Int.sub_mul,Int.one_mul,Int.reduceSub,and_self,true_and] <;> omega

theorem Axis.still (hg : x.gap c 8) : x.gap c 7 := by
  simp only [gap,sep] at *
  omega

theorem Axis.idx_sign (hL : L ≥ 49) (hx : x.ok L) (hc : 0 ≤ c) (hg : x.gap c 7) :
    (x.idx L ≤ 0 ∧ (x.lift c).idx (L+2) = x.idx L) ∨
    (0 < x.idx L ∧ 0 < (x.lift c).idx (L+2)) := by
  have a := (Axis.bounds hL hx).2.2.2.2
  have b := (Axis.bounds (by omega) (Axis.lift_ok hx hc hg)).2.2.2.2
  by_cases hk : x.k > 0
  · have := a hk
    have := b hk
    omega
  · have eq : x.k = 0 := by unfold ok at hx; omega
    simp only [idx, lift, eq, Int.zero_mul, Int.zero_add, up]
    split <;> omega

-- Only one coordinate can be near the boundary. Its sign depends on a
-- distance between marks and at most a ten-unit correction.
theorem near_bound (hL : L ≥ 49) (hx : x.ok L) (hc : 0 ≤ c) (he : c+7 ≤ L)
    (hg : x.gap c 7) (hi : 0 ≤ x.idx L) (n : Int) (hn : -10 ≤ n) (hn' : n ≤ 0) :
    (0 ≤ x.off L + 2*x.idx L + (2*L-1)*n ↔
     0 ≤ (x.lift c).off (L+2) + 2*(x.lift c).idx (L+2) + (2*(L+2)-1)*n) := by
  have ht : 0 ≤ x.t := by
    by_cases H : x.t < 0
    · simp [Axis.idx,hx.2.2.2.2.2.2.2.2.2 H] at hi
      exact hi
    · omega
  let k := x.k + 1 + n
  have aux : (0 ≤ 2*(k*L + x.t - x.a) + x.e - n ↔
      0 ≤ 2*(k*(L+2) + up c x.t - up c x.a) + x.e - n) := by
    have hl : 0 ≤ L := by omega
    have hk1 : k ≤ -2 → k*L ≤ (-2)*L := fun h => Int.mul_le_mul_of_nonneg_right h hl
    have hk2 : 2 ≤ k → 2*L ≤ k*L := fun h => Int.mul_le_mul_of_nonneg_right h hl
    have hk3 : k = -1 → k*L = -L := by intro h; rw [h]; simp
    have hk4 : k = 0 → k*L = 0 := by intro h; rw [h]; simp
    have hk5 : k = 1 → k*L = L := by intro h; rw [h]; simp
    simp only [Axis.ok, Axis.gap, sep] at hx hg
    rw [Int.mul_add]
    unfold up
    (repeat' split) <;> omega
  dsimp [k] at aux
  simp only [Axis.off, Axis.idx, Axis.lift, Int.add_mul, Int.one_mul, Int.mul_add,
    Int.sub_mul, Int.mul_one, Int.mul_comm L n, Int.mul_assoc] at aux ⊢
  omega

def coord (L : Int) (x y : Axis) := x.off L + 2*x.idx L + (2*L-1)*y.idx L

theorem far_bound (hL : L ≥ 49) (hx : x.ok L) (hy : 0 < y.idx L) :
    0 ≤ coord L x y := by
  have b := Axis.bounds hL hx
  have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ y.idx L by omega) (show 0 ≤ 2*L-1 by omega)
  simp only [Int.mul_one] at h
  unfold coord
  omega

theorem pos_legal_lift (hL : L ≥ 49) (hx : x.ok L) (hy : y.ok L) (hc : 0 ≤ c) (he : c+7 ≤ L)
    (gx : x.gap c 7) (gy : y.gap c 7) (hi : 0 ≤ x.idx L) :
    (0 ≤ coord L x y ↔ 0 ≤ coord (L+2) (x.lift c) (y.lift c)) := by
  rcases Axis.idx_sign hL hy hc gy with h|h
  · unfold coord
    rw [h.2]
    exact near_bound hL hx hc he gx hi _ (Axis.bounds hL hy).2.2.1 h.1
  · exact iff_of_true (far_bound hL hx h.1) (far_bound (by omega) (Axis.lift_ok hx hc gx) h.2)
def legal (L : Int) (x y : Axis) : Prop := 0 ≤ coord L x y ∧ 0 ≤ coord L y x

theorem bad (hL : L ≥ 49) (hx : x.ok L) (hi : x.idx L ≤ 0) (hj : y.idx L < 0) :
    ¬ 0 ≤ coord L x y := by
  have h := Int.mul_le_mul_of_nonneg_left (show y.idx L ≤ -1 by omega) (show 0 ≤ 2*L-1 by omega)
  have b := Axis.bounds hL hx
  simp only [Int.mul_neg,Int.mul_one] at h
  unfold coord
  omega

theorem legal_lift (hL : L ≥ 49) (hx : x.ok L) (hy : y.ok L) (hc : 0 ≤ c) (he : c+7 ≤ L)
    (gx : x.gap c 7) (gy : y.gap c 7) :
    (legal L x y ↔ legal (L+2) (x.lift c) (y.lift c)) := by
  have lx := Axis.lift_ok hx hc gx
  have ly := Axis.lift_ok hy hc gy
  have hL' : L+2 ≥ 49 := by omega
  have sx := Axis.idx_sign hL hx hc gx
  have sy := Axis.idx_sign hL hy hc gy
  unfold legal
  by_cases hi : 0 ≤ x.idx L
  · rw [pos_legal_lift hL hx hy hc he gx gy hi]
    by_cases hj : 0 ≤ y.idx L
    · rw [pos_legal_lift hL hy hx hc he gy gx hj]
    by_cases hi' : 0 < x.idx L
    · exact and_congr Iff.rfl (iff_of_true (far_bound hL hy hi') (far_bound hL' ly (by omega)))
    · have b := bad hL hx (by omega) (show y.idx L < 0 by omega)
      have b' := bad hL' lx (by omega) (show (y.lift c).idx (L+2) < 0 by omega)
      simp [b,b']
  · by_cases hj : 0 < y.idx L
    · rw [pos_legal_lift hL hy hx hc he gy gx (by omega)]
      exact and_congr (iff_of_true (far_bound hL hx hj) (far_bound hL' lx (by omega))) Iff.rfl
    · have b := bad hL hy (by omega) (show x.idx L < 0 by omega)
      have b' := bad hL' ly (by omega) (show (x.lift c).idx (L+2) < 0 by omega)
      simp [b,b']
end Grundy
