import MSSC.SliceInit
import MSSC.SliceBanks

/-! A complete transform from the two base addresses and the power.
All dimensions of the fixed matrix are literals in the program. -/
namespace MSSC.RAM.Flow.SliceK

variable {p q r a b c d H W k w n R : Nat} {m t v : Mem} {f g : Nat → Int}

def mapCmd (M : Kron.Matrix p q) : Cmd := .seq (init p q) (power M)

def mapCost (p q n : Nat) := 4*n+6+powerCost p q n 1

theorem map_eval (M : Kron.Matrix p q)
    (free : Buffers H W a b R) (cap : (max p q)^n ≤ R)
    (zero : m 2 = 0) (one : m 3 = 1) (base : m 20 = a) (dst : m 21 = b) (len : m 29 = n)
    (pos : 0 < p) (hp : p ≤ 2^k) (hq : q ≤ 2^k) (hc : ∀ i j, (M i j).natAbs ≤ 2^k)
    (hv : BoundedTape (p^n) w f) (src : Tape a (p^n) f m)
    (bits : 2*k*n+w+k+n+2 ≤ W) :
    ∃ t, Eval H W (mapCmd M) m t (mapCost p q n) ∧
      Head (front a b n) (front b a n) (q^n) 0 p q t ∧
      Tape (front a b n) (q^n) (transform M n f) t ∧ Saved a b R m t := by
  have high : p^n ≤ R := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_max_left ..) _) cap
  obtain ⟨u,start,head,same⟩ := init_eval zero one base dst len pos hp hq
    (free.last.down (by omega)) free.src (by omega)
  have data : Tape a (p^n) f u :=
    fun j hj => (same _ (by have := free.src; omega)).trans (src j hj)
  obtain ⟨t,run,ht,out,keep⟩ := power_eval (M:=M) (C:=1) (n:=n) (f:=f) (w:=w) free
    (by rwa [Nat.one_mul]) pos hp hc (by rw [Nat.one_mul]; exact hv) (by omega)
    (by rw [Nat.one_mul]; exact data) (by rw [Nat.one_mul]; exact head) (by omega)
  rw [Nat.one_mul] at ht out
  exact ⟨t,start.seq run,ht,out,fun j hj x y =>
    (keep j hj x y).trans (same _ (by omega))⟩

theorem mapCost_le (pos : 0 < p) (cap : (max p q)^n ≤ R) :
    mapCost p q n ≤ n*(R*(q*(6*p+3)+6)+17)+7 := by
  have h := powerCost_le (C:=1) (n:=n) (q:=q) (R:=R) (by rwa [Nat.one_mul]) pos
  unfold mapCost
  rw [Nat.mul_add] at h
  rw [Nat.mul_add]
  omega

end MSSC.RAM.Flow.SliceK
