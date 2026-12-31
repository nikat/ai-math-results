import MSSC.RingCost
import MSSC.RingSize

/-! Cost of computing both capacities, placing the buffers and running
the contraction. A single rank word already pays for the cyclic setup,
and the transforms cover the cost of computing the tensor volume. -/
namespace MSSC.RAM.Flow.RingK
open SliceK FoldK

variable {p q s r n Q u k L β j E : Nat}

def totalCost (p q s r n Q u k : Nat) :=
  sizeCost k n + (12 + groupCost p q s r n Q u k)

def totalDegree (p q s r j u : Nat) := 1 + groupDegree p q s r j u

theorem total_cost_le {R : Nat} (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r)
    (cap : Q*volume p q s r n ≤ R) :
    totalCost p q s r n Q u k ≤
      n*(R*perEntry p q s r+55) + r^n*(rowCost u Q k+8) + 20*k + 156 := by
  have h := group_cost (k:=k) (u:=u) p₀ q₀ r₀ cap
  unfold totalCost sizeCost
  rw [Nat.mul_add n] at h ⊢
  omega

theorem total_cost (r₀ : 0 < r) :
    totalCost p q s r n Q u k ≤ 2*groupCost p q s r n Q u k := by
  have first := Nat.le_mul_of_pos_left (rowCost u Q k+8) (Nat.pow_pos r₀ (n:=n))
  have setup : 20*k+88 ≤ rowCost u Q k+8 := by
    unfold rowCost kernelCost
    omega
  unfold totalCost sizeCost groupCost pairManyCost loopCost mapManyCost
  omega

theorem total_rate (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r)
    (pos : 0 < Q) (digit : 0 < u) (size : n ≤ L) (he : E ≤ L)
    (limit : Q ≤ (L+β+2)^j * 2^E) :
    totalCost p q s r n Q u (boundK L β j u) + 8*(Q*volume p q s r n + block u Q) ≤
      (L+β+2)^totalDegree p q s r j u * (2^(E+L/u) * volume p q s r n) := by
  have core := group_rate (s:=s) p₀ q₀ r₀ pos digit size he limit
  have init := total_cost (p:=p) (q:=q) (s:=s) (n:=n) (Q:=Q) (u:=u)
    (k:=boundK L β j u) r₀
  rw [totalDegree,Nat.pow_add _ 1,Nat.pow_one,Nat.mul_assoc]
  apply Nat.le_trans _ (Nat.mul_le_mul (show 2 ≤ L+β+2 by omega) core)
  omega

open MSSC.ExactFilter

variable {J K B A i t : Nat} {ps : List Joint.Pool} {rs : List Nat}

private theorem trial_combine (a b c d e : Nat) :
    a*b*(c*(d*e)) ≤ a*c*(d*b*e) := Nat.le_of_eq (by ac_rfl)

theorem trial_total_rate (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r)
    (h : Caps A B (2^bitWidth J K) 1 1 ps rs) (len : ps.length = J)
    (hk : K ≤ 2^L) (hb : B ≤ L+β+10) (hi : i < J) (hu : 0 < u) (size : n ≤ L)
    (ht : 0 < t ∧ t ≤ limit (B*2^bitWidth J K)) :
    let Q := (rs.take i).prod * t
    limit (B*2^bitWidth J K) * (totalCost p q s r n Q u (boundK L β (24*J+1) u) +
      8*(Q*volume p q s r n + block u Q)) ≤
      (L+β+2)^(24+totalDegree p q s r (24*J+1) u) *
        (2^(rate J K (i+1)+L/u+L/J) * volume p q s r n) := by
  obtain ⟨pos,bound⟩ := trial_size h len hk hb hi ht
  have core := total_rate (s:=s) p₀ q₀ r₀ pos hu size (rate_le (J:=J) (i:=i+1) hk) bound
  refine Nat.le_trans (Nat.mul_le_mul (interval_size (by omega : 0 < J) hk hb) core) ?_
  rw [Nat.pow_add _ 24,Nat.pow_add 2 _ (L/J)]
  exact trial_combine ..

end MSSC.RAM.Flow.RingK
