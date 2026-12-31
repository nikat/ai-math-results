import MSSC.SpliceLinked

/-! A fixed retry count for a family distinguished by field masks.
The word bound is polynomial whenever the address length is polynomial. -/
namespace MSSC.RAM.Flow.ReplayK
open SpliceK ArchiveK Covering Covering.Bundle ExactFilter Mixed Cells
open LetterK MosaicK RingK FoldK FuseK ScoreK

variable {n β k s r w K N digit cap J d : Nat} {L : Spec s r}
    {ρ : Roles} {f g h : Table n}

def rounds (n : Nat) := 3*n+1

theorem length_le (ps : List (Part n)) (nd : (ps.map fieldTag).Nodup) :
    ps.length ≤ 2^n := by
  have h := nd.length_le_of_subset (l₂ := List.range (2^n)) (by
    intro a ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (fieldTag_lt p))
  simpa only [List.length_map,List.length_range] using h

theorem active_le (ps : List (Part n)) (nd : (ps.map fieldTag).Nodup) :
    (active ps).length ≤ 2^(3*n) := by
  have bound (xs : List (Part n)) : (active xs).length ≤ 2^(2*n)*xs.length := by
    unfold active
    induction xs with
    | nil => simp
    | cons p xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact Nat.add_le_add ih (active_bound p.plan p.field p.opened p.maps)
  rw [show 3*n = 2*n+n by omega,Nat.pow_add]
  exact Nat.le_trans (bound ps) (Nat.mul_le_mul_left _ (length_le ps nd))

theorem keyCount_le (ps : List (Part n)) (nd : (ps.map fieldTag).Nodup) :
    keyCount ps ≤ 2^(3*n) := by
  rw [keyCount_eq]
  exact active_le ps nd

theorem complete (β k : Nat) (f g h : Table n) (ps : List (Part n))
    (ok : InRange β k h) (uniform : Uniform ps ρ cap) (ne : ps ≠ [])
    (hj : 0 < J) (nd : (ps.map fieldTag).Nodup) :
    let ts := retryParts β k f g h ρ cap J ps (rounds n)
    active (Bundle.remaining ps ts) = [] ∧ finish ts (active ps) = (passes ts (active ps)).1 := by
  dsimp only
  rw [← remaining_active]
  obtain ⟨budget,len,_⟩ := retryParts_budget β k f g h ps ok uniform ne hj (rounds n)
  apply no_fallback budget
  rw [len,rounds,Nat.pow_succ]
  have := active_le ps nd
  have := Nat.two_pow_pos (3*n)
  omega

theorem no_keys (β k : Nat) (f g h : Table n) (ps : List (Part n))
    (ok : InRange β k h) (uniform : Uniform ps ρ cap) (ne : ps ≠ [])
    (hj : 0 < J) (nd : (ps.map fieldTag).Nodup) :
    keyCount (Bundle.remaining ps (retryParts β k f g h ρ cap J ps (rounds n))) = 0 := by
  rw [keyCount_eq,(complete β k f g h ps ok uniform ne hj nd).1]
  rfl

theorem log_le (ps : List (Part n)) (nd : (ps.map fieldTag).Nodup) :
    ps.length.log2 ≤ n := by
  by_cases z : ps.length = 0
  · simp [z]
  have := length_le ps nd
  have := Nat.two_pow_pos n
  exact Nat.le_of_lt_succ ((Nat.log2_lt z).mpr (by rw [Nat.pow_succ]; omega))

theorem score_le (ps : List (Part n)) (β J : Nat) (nd : (ps.map fieldTag).Nodup) :
    scoreWidth n β J (n+2*n+(ps.length.log2+1)) ≤ (200*J+700)*(n+β+2) := by
  have len := log_le ps nd
  have hb := Nat.mul_le_mul_right (J+1)
    (show n+2*n+(ps.length.log2+1) ≤ 4*(n+β+2) by omega)
  rw [Nat.mul_assoc 4, Nat.mul_comm (n+β+2), Nat.succ_mul J (n+β+2)] at hb
  have hs := Nat.mul_le_mul_left J (show 2 ≤ n+β+2 by omega)
  unfold scoreWidth trialBits Exact.filterWidth
  rw [Nat.add_mul (200*J),Nat.mul_assoc 200,Nat.add_mul (24*J),Nat.mul_assoc 24]
  omega

variable (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (sheets : (i : Nat) → i < J → Sheet n i K w L)
    (ps : List (Part n)) (β cap : Nat)

def slope (L : Spec s r) (K w J : Nat) := capBits L K w + (200*J+700) + 16

theorem width_linear (nd : (ps.map fieldTag).Nodup) :
    width Z sheets ps β cap ≤ (peak Z sheets ps β cap).log2 +
      slope L K w J * (n+β+2) + tensorWidth Z n β J := by
  have score := score_le ps β J nd
  have coeff := Nat.mul_le_mul_left (capBits L K w) (show n+1 ≤ n+β+2 by omega)
  rw [width,capWidth,slope,Nat.add_mul _ 16,Nat.add_mul (capBits L K w)]
  omega

def degree (J d : Nat) :=
  max d (max ((slope L K w J).log2+2)
    (groupWidthDegree (combined w (Kron.factors Z.plan)).widthConstant
      (24*J+1) digit (axisExponent J))) + 2

theorem width_le (nd : (ps.map fieldTag).Nodup)
    (log : (peak Z sheets ps β cap).log2 ≤ (n+β+2)^d) :
    width Z sheets ps β cap ≤ (n+β+2)^degree Z J d := by
  let B := n+β+2
  let c := slope L K w J
  let a := groupWidthDegree (combined w (Kron.factors Z.plan)).widthConstant
      (24*J+1) digit (axisExponent J)
  let e := max d (max (c.log2+2) a)
  have two : 2 ≤ B := by unfold B; omega
  have scale : c*B ≤ B^(c.log2+2) := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.pow_le_pow_left two _))
  have mono (k : Nat) (hk : k ≤ e) : B^k ≤ B^e := Nat.pow_le_pow_right (by omega) hk
  have one := Nat.le_trans log (mono d (Nat.le_max_left ..))
  have mid := Nat.le_trans scale (mono _ (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)))
  have end₀ := mono a (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  apply Nat.le_trans (width_linear Z sheets ps β cap nd)
  change (peak Z sheets ps β cap).log2+c*B+B^a ≤ B^(e+2)
  rw [Nat.pow_add]
  have pad : B^e * 4 ≤ B^e * B^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left two 2)
  omega

end MSSC.RAM.Flow.ReplayK
