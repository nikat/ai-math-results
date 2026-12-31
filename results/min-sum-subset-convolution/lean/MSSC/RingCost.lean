import MSSC.RingMapPair
import MSSC.RingRoom
import MSSC.ExactSlack

/-! Charge one cyclic kernel and three copies per rank word. The tensor
buffers scale with the number of residues. All words share one cyclic
workspace, whose capacity is charged just once. -/
namespace MSSC.RAM.Flow.RingK
open SliceK FoldK

variable {p q s r n R Q u k L β j E : Nat}

def loopCost (u Q k N : Nat) := N*(rowCost u Q k+8)+1

def groupCost (p q s r n Q u k : Nat) :=
  pairManyCost p q r n Q + (8+(loopCost u Q k (r^n)+(5+mapManyCost r s n Q)))

theorem group_cost (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r)
    (cap : Q*volume p q s r n ≤ R) :
    groupCost p q s r n Q u k ≤
      n*(R*perEntry p q s r+51) + r^n*(rowCost u Q k+8) + 44 := by
  unfold volume at cap
  have xp : Q*(max p r)^n ≤ R :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) cap
  have yp : Q*(max q r)^n ≤ R :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) cap
  have zp : Q*(max r s)^n ≤ R :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) cap
  have x := mapManyCost_le p₀ xp
  have y := mapManyCost_le q₀ yp
  have z := mapManyCost_le r₀ zp
  have eq : R*perEntry p q s r+51 =
      R*(r*(6*p+3)+6)+17 + (R*(r*(6*q+3)+6)+17) + (R*(s*(6*r+3)+6)+17) := by
    unfold perEntry
    simp only [Nat.mul_add]
    omega
  rw [eq,Nat.mul_add n,Nat.mul_add n]
  unfold groupCost pairManyCost loopCost
  omega

private theorem group_bound {M : Nat} (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r)
    (pos : 0 < Q) (digit : 0 < u) (km : kernelCost u Q k + 8*block u Q ≤ M) :
    groupCost p q s r n Q u k + 8*(Q*volume p q s r n + block u Q) ≤
      (n+1)*(perEntry p q s r+113)*(M*volume p q s r n) := by
  let V := volume p q s r n
  let C := perEntry p q s r
  let X := M*V
  have rp : r^n ≤ V := Nat.pow_le_pow_left (by omega) n
  have vp : 0 < V := Nat.lt_of_lt_of_le (Nat.pow_pos r₀) rp
  have bv : Q ≤ block u Q := fits_scratch digit (Nat.le_refl _)
  have qm : Q ≤ M := by omega
  have mx : M ≤ X := Nat.le_mul_of_pos_right _ vp
  have qv : Q*V ≤ X := Nat.mul_le_mul_right V qm
  have row : rowCost u Q k+8 ≤ 60*M := by unfold rowCost; omega
  have loop : r^n*(rowCost u Q k+8) ≤ 60*X := by
    rw [show 60*X = V*(60*M) by unfold X; ac_rfl]
    exact Nat.mul_le_mul rp row
  have maps : Q*V*C+51 ≤ (C+113)*X := by
    rw [Nat.add_mul,Nat.mul_comm C X]
    have := Nat.mul_le_mul_right C qv
    omega
  have core : groupCost p q s r n Q u k ≤ n*(Q*V*C+51) + r^n*(rowCost u Q k+8) + 44 :=
    group_cost p₀ q₀ r₀ (Nat.le_refl _)
  change groupCost p q s r n Q u k + 8*(Q*V+block u Q) ≤ (n+1)*(C+113)*X
  rw [Nat.mul_assoc (n+1),Nat.succ_mul n]
  have main := Nat.mul_le_mul_left n maps
  have tail : 113*X ≤ (C+113)*X := Nat.mul_le_mul_right X (by omega)
  omega

def groupDegree (p q s r j u : Nat) :=
  1+((perEntry p q s r+113).log2+1)+workDegree j u

theorem group_rate (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r)
    (pos : 0 < Q) (digit : 0 < u) (size : n ≤ L) (he : E ≤ L)
    (limit : Q ≤ (L+β+2)^j * 2^E) :
    groupCost p q s r n Q u (boundK L β j u) + 8*(Q*volume p q s r n + block u Q) ≤
      (L+β+2)^groupDegree p q s r j u * (2^(E+L/u) * volume p q s r n) := by
  let P := L+β+2
  let C := perEntry p q s r
  have base : 2 ≤ P := by unfold P; omega
  have layers : n+1 ≤ P^1 := by rw [Nat.pow_one]; unfold P; omega
  have entries : C+113 ≤ P^((C+113).log2+1) :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.pow_le_pow_left base _)
  refine Nat.le_trans (group_bound p₀ q₀ r₀ pos digit (kernel_rate pos digit he limit)) ?_
  have rate := Nat.mul_le_mul layers entries
  rw [←Nat.pow_add] at rate
  rw [groupDegree,Nat.pow_add _ _ (workDegree j u),
    Nat.mul_assoc _ (P^workDegree j u),←Nat.mul_assoc (P^workDegree j u)]
  exact Nat.mul_le_mul_right _ rate

open MSSC.ExactFilter

private theorem regroup (a b c d e : Nat) :
    a*b*(c*(d*e)) ≤ a*c*(d*b*e) := Nat.le_of_eq (by ac_rfl)

variable {J K B A i t : Nat} {ps : List Joint.Pool} {rs : List Nat}

/-- A common bound on the number of trials times the cost of any
candidate, for one batched tensor contraction per candidate. -/
theorem trial_group_rate (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r)
    (h : Caps A B (2^bitWidth J K) 1 1 ps rs) (len : ps.length = J)
    (hk : K ≤ 2^L) (hb : B ≤ L+β+10) (hi : i < J) (hu : 0 < u) (size : n ≤ L)
    (ht : 0 < t ∧ t ≤ limit (B*2^bitWidth J K)) :
    let Q := (rs.take i).prod * t
    limit (B*2^bitWidth J K) * (groupCost p q s r n Q u (boundK L β (24*J+1) u) +
      8*(Q*volume p q s r n + block u Q)) ≤
      (L+β+2)^(24+groupDegree p q s r (24*J+1) u) *
        (2^(rate J K (i+1)+L/u+L/J) * volume p q s r n) := by
  obtain ⟨pos,bound⟩ := trial_size h len hk hb hi ht
  have core := group_rate (s:=s) p₀ q₀ r₀ pos hu size (rate_le (J:=J) (i:=i+1) hk) bound
  refine Nat.le_trans (Nat.mul_le_mul (interval_size (by omega : 0 < J) hk hb) core) ?_
  rw [Nat.pow_add _ 24,Nat.pow_add 2 _ (L/J)]
  exact regroup ..

end MSSC.RAM.Flow.RingK
