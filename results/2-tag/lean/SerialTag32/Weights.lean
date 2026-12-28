import SerialTag32.Stripes

/-! The two zero counts that make the lossless use of destructive
filtering possible. The payload on the even track is arbitrary. -/
namespace SerialTag32
namespace Shrink
open Ring Capacity

theorem zeros_append (u v : Bits) : zeros (u ++ v) = zeros u + zeros v := by
  induction u with
  | nil => simp [zeros]
  | cons x u ih => cases x <;> simp [zeros, ih] <;> omega

theorem zeros_weave (u v : Bits) (h : u.length = v.length) :
    zeros (weave u v) = zeros u + zeros v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [weave,zeros]
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      cases x <;> cases y <;> simp only [weave,zeros, ih v (Nat.succ.inj h)] <;> omega

@[simp] theorem zeros_blank (n : Nat) : zeros (blank n) = n := by
  induction n <;> simp_all [zeros, blank, List.replicate_succ]

@[simp] theorem zeros_full (n : Nat) : zeros (full n) = 0 := by
  induction n <;> simp_all [zeros, full, List.replicate_succ]

theorem complement (v : Bits) : zeros (toggled true v) + zeros v = v.length := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    cases x <;> simp [zeros,toggled] at ih ⊢ <;> omega

theorem zeros_stripe (n : Nat) : zeros (stripe n) = n := by
  rw [stripe, zeros_weave _ _ (by simp), zeros_full, zeros_blank, Nat.zero_add]

/-- M = 4*n. A contains the same two logical quarters as B.
The last bit v can be exchanged with the equal lead bit k without
affecting the answer. -/
def payload (n : Nat) (data : Bits) := weave data (penult n)
def prepared (n : Nat) (data : Bits) := penult (2*n) ++ payload n data
def drained (n : Nat) := blank (4*n) ++ weave (blank (2*n)) (both n)

theorem payload_length {n : Nat} (pos : 0 < n) {data : Bits}
    (len : data.length = 2*n) : (payload n data).length = 4*n := by
  rw [payload, weave_length _ _ (by rw [len,penult_length pos]), len]; omega

theorem first_count {n : Nat} (pos : 0 < n) {data : Bits} (len : data.length = 2*n)
    (sz : ∃ k : Nat, 4*n = 2^k) :
    zeros (encode (prepared n data)) = 4*n := by
  have pos' : 0 < 2*n := by omega
  have l := payload_length pos len
  have s : Size (payload n data) := by unfold Size; rw [l]; exact sz
  have eq : (penult (2*n)).length = (payload n data).length := by
    rw [penult_length pos', l]; omega
  let w := xorBits (encode data) (stripe n)
  have wl : w.length = 2*n := by simp [w,xorBits,len]
  have z : encode (payload n data) = weave w (stripe n) := by
    rw [payload, interleaved _ _ (by rw [len, penult_length pos]),enc_penult pos]
  have p : xorBits (stripe (2*n)) (weave w (stripe n)) =
      weave (toggled true w) (stripe n) := by
    rw [show stripe (2*n) = weave (full (2*n)) (blank (2*n)) by rfl,
      xor_weave (full (2*n)) (blank (2*n)) w (stripe n) (by simp) (wl.trans (stripe_length n).symm),
      xor_full w _ wl, (xor_zero _ _ (stripe_length n)).2]
  rw [prepared, halves _ _ eq s, enc_penult pos', z, p, zeros_append]
  rw [zeros_weave _ _ (by simp [toggled,wl]), zeros_weave _ _ (by simp [wl]),
    zeros_stripe]
  have := complement w
  omega

theorem second_count {n : Nat} (pos : 0 < n) (sz : ∃ k : Nat, 4*n = 2^k) :
    zeros (encode (drained n)) = 4*n := by
  let w := weave (blank (2*n)) (both n)
  have wl : w.length = 4*n := by
    rw [show w = _ from rfl, weave_length _ _ (by rw [blank_length,both_length pos]),
      blank_length]
    omega
  have s : Size w := by unfold Size; rw [wl]; exact sz
  have l : (blank (4*n)).length = w.length := by rw [blank_length,wl]
  have z : zeros (encode (both n)) = n := by
    rw [enc_both pos, zeros_weave _ _ (by simp), zeros_blank, zeros_full, Nat.add_zero]
  have e : zeros (encode w) = 2*n := by
    unfold w
    rw [interleaved _ _ (by rw [blank_length,both_length pos]), enc_blank,
      (xor_zero (encode (both n)) (2*n) (by rw [encode_length,both_length pos])).2,
      zeros_weave _ _ rfl,z]; omega
  change zeros (encode (blank (4*n) ++ w)) = _
  rw [halves _ _ l s,enc_blank,
    (xor_zero _ _ (show (encode w).length = 4*n by rw [encode_length,wl])).2,
    zeros_append,e]; omega

end Shrink
end SerialTag32
