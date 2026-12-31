import MSSC.HistBuild
import MSSC.RingRate
import MSSC.RingWidth

/-! Account for clearing the dense inputs and scattering two streams
before the cyclic contraction. The record lengths remain explicit. -/
namespace MSSC.RAM.Flow.HistK
open RingK FoldK

variable {p q s r n Q u k L β j E A B c M w h : Nat}

def total (p q s r n Q u k A B : Nat) :=
  RingK.totalCost p q s r n Q u k + (cost p n Q A + cost q n Q B)

def recordDegree (p q s r j u : Nat) := 1 + RingK.totalDegree p q s r j u

theorem record_cost (r₀ : 0 < r) :
    total p q s r n Q u k A B + 8*(Q*SliceK.volume p q s r n + block u Q) ≤
      3*(groupCost p q s r n Q u k + 8*(Q*SliceK.volume p q s r n + block u Q)) +
      18*(A+B) := by
  have left : Q*p^n ≤ Q*SliceK.volume p q s r n :=
    Nat.mul_le_mul_left Q (Nat.pow_le_pow_left (by omega) _)
  have right : Q*q^n ≤ Q*SliceK.volume p q s r n :=
    Nat.mul_le_mul_left Q (Nat.pow_le_pow_left (by omega) _)
  have init : 8*n+30 ≤ groupCost p q s r n Q u k := by
    unfold groupCost SliceK.pairManyCost SliceK.mapManyCost
    omega
  have main := total_cost (p:=p) (q:=q) (s:=s) (n:=n) (Q:=Q) (u:=u) (k:=k) r₀
  unfold total cost initCost
  omega

theorem record_rate (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r)
    (pos : 0 < Q) (digit : 0 < u) (size : n ≤ L) (he : E ≤ L)
    (limit : Q ≤ (L+β+2)^j * 2^E) :
    total p q s r n Q u (boundK L β j u) A B + 8*(Q*SliceK.volume p q s r n + block u Q) ≤
      (L+β+2)^recordDegree p q s r j u * (2^(E+L/u) * SliceK.volume p q s r n) +
      18*(A+B) := by
  have core := group_rate (s:=s) p₀ q₀ r₀ pos digit size he limit
  refine Nat.le_trans (record_cost r₀) (Nat.add_le_add_right ?_ _)
  rw [recordDegree,totalDegree,←Nat.add_assoc 1 1,Nat.pow_add _ (1+1),Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.le_trans (by decide : 3 ≤ 2^(1+1))
    (Nat.pow_le_pow_left (by omega) _)) core

def word (c n u Q k M w : Nat) :=
  max (RingK.groupWidth c n u Q k (M+w)) (width c n k M w)

theorem word_eq :
    word c n u Q k M w = RingK.groupWidth c n u Q k (M+w) := by
  unfold word width groupWidth rowWidth kernelWidth
  omega

theorem word_bound (power : n ≤ L) (fits : Q ≤ 2^boundK L β j u)
    (pos : 0 < Q) (src : M+w ≤ (L+β+2)^h) :
    word c n u Q (boundK L β j u) M w ≤ (L+β+2)^RingK.groupWidthDegree c j u h := by
  rw [word_eq]
  exact group_width power fits pos src

open MSSC.ExactFilter

variable {J K D F i t : Nat} {ps : List Joint.Pool} {rs : List Nat}

private theorem combine (a b c d e : Nat) :
    a*b*(c*(d*e)) ≤ a*c*(d*b*e) := Nat.le_of_eq (by ac_rfl)

theorem trial_record_rate (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r)
    (cap : Caps F D (2^bitWidth J K) 1 1 ps rs) (len : ps.length = J)
    (hk : K ≤ 2^L) (hb : D ≤ L+β+10) (hi : i < J) (hu : 0 < u) (size : n ≤ L)
    (ht : 0 < t ∧ t ≤ limit (D*2^bitWidth J K)) :
    let Q := (rs.take i).prod * t
    limit (D*2^bitWidth J K) * (total p q s r n Q u (boundK L β (24*J+1) u) A B +
      8*(Q*SliceK.volume p q s r n + block u Q)) ≤
      (L+β+2)^(24+recordDegree p q s r (24*J+1) u) *
        (2^(rate J K (i+1)+L/u+L/J) * SliceK.volume p q s r n) +
        18*(A+B)*limit (D*2^bitWidth J K) := by
  obtain ⟨pos,bound⟩ := trial_size cap len hk hb hi ht
  have core := record_rate (s:=s) (A:=A) (B:=B) p₀ q₀ r₀ pos hu size
    (rate_le (J:=J) (i:=i+1) hk) bound
  refine Nat.le_trans (Nat.mul_le_mul_left _ core) ?_
  rw [Nat.mul_add,Nat.mul_comm (18*(A+B))]
  refine Nat.add_le_add_right (Nat.le_trans
    (Nat.mul_le_mul_right _ (interval_size (by omega : 0 < J) hk hb)) ?_) _
  rw [Nat.pow_add _ 24,Nat.pow_add 2 _ (L/J)]
  exact combine ..

end MSSC.RAM.Flow.HistK
