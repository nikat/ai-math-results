import ClockSpectra.Pump
/-! A periodic growth certificate with a remainder of one block. -/
namespace ClockSpectra.Pump
open Profile

def copies (w : W) : Nat → W
  | 0 => []
  | n+1 => w ++ copies w n

theorem copies_length (w : W) (n : Nat) : (copies w n).length = w.length*n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies,ih,Nat.mul_succ,Nat.add_comm]

def pairTest (P : Rules) (p : List Bool) (n : Nat) : Bool :=
  let w := P 1
  connected P && !w.isEmpty && decide (3 ≤ n) &&
    feed P (w++w) p == p && run P (w++w) p == copies w n &&
    run P w p == w ++ w

theorem pair_sound {P : Rules} {p : List Bool} {n : Nat}
    (h : pairTest P p n = true) : HasClass P .I := by
  let w := P 1
  have h' : ((((connected P = true ∧ w ≠ []) ∧ 3 ≤ n) ∧ feed P (w++w) p = p) ∧
    run P (w++w) p = copies w n) ∧ run P w p = w ++ w := by
    simpa only [pairTest,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
      List.isEmpty_eq_false_iff,decide_eq_true_eq] using h
  obtain ⟨⟨⟨⟨⟨hc,hw⟩,hn⟩,hf⟩,he⟩,hl⟩ := h'
  have ap (i j) : copies w i ++ copies w j = copies w (i+j) := by
    induction i with
    | zero => simp [copies]
    | succ i ih => rw [copies,List.append_assoc,ih,Nat.succ_add,copies]
  have step (m : Nat) (hm : 0 < m) : ∃ k, m < k ∧ run P (copies w m) p = copies w k := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      match m with
      | 0 => contradiction
      | 1 => exact ⟨2,by decide,by simp [copies,hl]⟩
      | 2 => exact ⟨n,hn,by simpa [copies] using he⟩
      | k+3 =>
        obtain ⟨l,hm',hh⟩ := ih (k+1) (by omega) (by omega)
        refine ⟨n+l,by omega,?_⟩
        rw [copies,copies,←List.append_assoc,run_append,hf,he,hh,ap]
  apply Binary.classI
  intro hp
  obtain ⟨N,hN⟩ := all_bounded hc hp w
  have grow (i : Nat) : ∃ q m, i < m ∧ run P w q = copies w m := by
    induction i with
    | zero => exact ⟨[],1,by decide,by simp [copies,run]⟩
    | succ i ih =>
      obtain ⟨q,m,hm,hq⟩ := ih
      obtain ⟨k,hk,he'⟩ := step m (by omega)
      exact ⟨q++p,k,by omega,by rw [NonErase.chain,hq,he']⟩
  obtain ⟨q,m,hm,hq⟩ := grow N
  specialize hN q
  rw [hq,copies_length] at hN
  have hs := Nat.mul_le_mul_right m (List.length_pos_iff.mpr hw)
  rw [Nat.one_mul] at hs
  omega

end ClockSpectra.Pump
