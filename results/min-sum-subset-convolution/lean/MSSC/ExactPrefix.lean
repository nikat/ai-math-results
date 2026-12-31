import MSSC.ExactRetry

/-! Prefix bounds apply to rejected multipliers as well as the winner.
The fixed number of stages contributes only a fixed polynomial degree
to the size of the residue domain. -/
namespace MSSC.ExactFilter
open Joint

variable {n β J K B A m u Q i q : Nat} {ps : List Pool} {rs : List Nat}

theorem Caps.first (h : Caps A B u m Q ps rs) (i : Nat) :
    0 < (rs.take i).prod ∧ (rs.take i).prod ≤ (limit (B*u))^i ∨ ps.length < i := by
  induction i generalizing m Q ps rs with
  | zero => simp
  | succ i ih =>
    cases ps with
    | nil => exact .inr (Nat.succ_pos _)
    | cons P ps =>
      cases rs with
      | nil => contradiction
      | cons q rs =>
        obtain ⟨⟨pos,le⟩,_,tail⟩ := h
        rcases ih tail with ⟨gt,bound⟩|over
        · rw [List.take_succ_cons,List.prod_cons,Nat.pow_succ']
          exact .inl ⟨Nat.mul_pos pos gt,Nat.mul_le_mul le bound⟩
        · exact .inr (Nat.succ_lt_succ over)

theorem Caps.report_at (h : Caps A B u m Q ps rs) (hi : i < ps.length) :
    m*u^(i+1) * count (Q*(rs.take (i+1)).prod) ps[i] ≤ A * ps[i].cap := by
  induction i generalizing m Q ps rs with
  | zero =>
    cases ps with
    | nil => contradiction
    | cons P ps =>
      cases rs with
      | nil => contradiction
      | cons q rs =>
        obtain ⟨_,cap,_⟩ := h
        simpa using cap
  | succ i ih =>
    cases ps with
    | nil => contradiction
    | cons P ps =>
      cases rs with
      | nil => contradiction
      | cons q rs =>
        obtain ⟨_,_,tail⟩ := h
        rw [List.take_succ_cons,List.prod_cons,Nat.pow_succ' (n:=i+1),←Nat.mul_assoc,←Nat.mul_assoc Q]
        exact ih tail (Nat.lt_of_succ_lt_succ hi)

theorem partial_size (hk : K ≤ 2^n) (hb : B ≤ n+β+10) (hi : i ≤ J) :
    (limit (B*2^(bitWidth J K)))^i ≤ (n+β+2)^(24*J+1) * 2^(min K.log2 (bitWidth J K*i)) := by
  let P := n+β+2
  let w := bitWidth J K
  have two : 2 ≤ P := by unfold P; omega
  have total : w*i ≤ K.log2 + 1 + 3*J := by
    apply Nat.le_trans (Nat.mul_le_mul_left w hi)
    unfold w bitWidth
    rw [Nat.add_mul,Nat.mul_comm _ J]
    have := Nat.div_add_mod (K.log2+1) J
    omega
  calc
    (limit (B*2^w))^i ≤ (P^20*2^w)^i := Nat.pow_le_pow_left (trial_bound hk hb) _
    _ = P^(20*i)*2^(w*i) := by rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
    _ ≤ P^(20*i)*2^(3*J+1+min K.log2 (w*i)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ P^(20*i)*(P^(3*J+1)*2^(min K.log2 (w*i))) := by
      rw [Nat.pow_add _ (3*J+1)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left two _))
    _ ≤ P^(24*J+1)*2^(min K.log2 (w*i)) := by
      rw [←Nat.mul_assoc,←Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem trial_size (h : Caps A B (2^bitWidth J K) 1 1 ps rs) (len : ps.length = J)
    (hk : K ≤ 2^n) (hb : B ≤ n+β+10) (hi : i < J)
    (hq : 0 < q ∧ q ≤ limit (B*2^bitWidth J K)) :
    0 < (rs.take i).prod * q ∧ (rs.take i).prod * q ≤
      (n+β+2)^(24*J+1) * 2^(min K.log2 (bitWidth J K*(i+1))) := by
  obtain ⟨pos,le⟩ := (h.first i).resolve_right (by omega)
  refine ⟨Nat.mul_pos pos hq.1,Nat.le_trans (Nat.mul_le_mul le hq.2) ?_⟩
  rw [←Nat.pow_succ]
  exact partial_size hk hb hi

end MSSC.ExactFilter
