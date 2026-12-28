import SerialTag32.Expansion

/-! The markers counted in Weights are exactly the last bits sent and
received by the shrink protocol, in most-significant-bit-first order. -/
namespace SerialTag32
namespace Shrink
open Ring Capacity Growth Memory

theorem weave_append (a b u v : Bits) (h : a.length = b.length) :
    weave (a ++ u) (b ++ v) = weave a b ++ weave u v := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [weave]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.cons_append, weave, ih b (Nat.succ.inj h)]

theorem blank_weave (n : Nat) : weave (blank n) (blank n) = blank (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : blank (n+1) = false :: blank n := by simp [blank,List.replicate_succ]
    rw [eq,weave,ih,Nat.mul_succ]
    simp only [blank, List.replicate_succ]

theorem blank_add (n m : Nat) : blank n ++ blank m = blank (n+m) :=
  List.replicate_append_replicate

theorem penult_form {n : Nat} (pos : 0 < n) :
    penult n = blank (2*(n-1)) ++ [true,false] := by
  unfold penult last
  conv => lhs; arg 2; rw [← blank_end pos]
  rw [weave_append _ _ _ _ rfl, blank_weave]
  rfl

theorem both_form {n : Nat} (_pos : 0 < n) :
    both n = blank (2*(n-1)) ++ [true,true] := by
  rw [both, last, weave_append _ _ _ _ rfl, blank_weave]
  rfl

theorem tail_form {n : Nat} (pos : 0 < n) :
    weave (blank (2*n)) (both n) = blank (4*n-3) ++ [true,false,true] := by
  rw [both_form pos]
  conv => lhs; arg 1
          rw [show 2*n = 2*(n-1)+2 by omega, ← blank_add]
  rw [weave_append _ _ _ _ rfl, blank_weave,
    show 4*n-3 = 2*(2*(n-1))+1 by omega, ← blank_add, List.append_assoc]
  rfl

theorem payload_form {n : Nat} (pos : 0 < n) {data : Bits}
    (len : data.length = 2*n) :
    ∃ d c, d.length = 4*n-3 ∧ payload n data = d ++ [true,c,false] := by
  let j := 2*(n-1)
  have h : j+2 = data.length := by unfold j; omega
  have eq := List.take_append_drop j data
  have h1 : (data.take j).length = j := List.length_take_of_le (by omega)
  have h2 : (data.drop j).length = 2 := by rw [List.length_drop]; omega
  obtain ⟨a,r,er⟩ := List.exists_cons_of_length_pos (show 0 < (data.drop j).length by omega)
  rw [er,List.length_cons] at h2
  obtain ⟨b,s,es⟩ := List.exists_cons_of_length_pos (show 0 < r.length by omega)
  rw [es,List.length_cons] at h2
  have : s = [] := List.length_eq_zero_iff.mp (by omega)
  subst s
  rw [er,es] at eq
  let y := weave (data.take j) (blank j)
  refine ⟨y ++ [a],b,?_,?_⟩
  · rw [List.length_append, show y.length = 2*j from
      (weave_length _ _ (h1.trans (blank_length j).symm)).trans (by rw [h1])]
    simp; unfold j; omega
  · unfold payload
    rw [penult_form pos]
    conv => lhs; arg 1; rw [← eq]
    rw [weave_append _ _ _ _ (h1.trans (blank_length j).symm),List.append_assoc]
    rfl

theorem full_encode {m : Nat} (pos : 0 < m) :
    encode (full m) = last m := by
  cases m with
  | zero => contradiction
  | succ n =>
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : full (n+1+1) = true :: full (n+1) := by simp [full,List.replicate_succ]
      have h : ∀ t i, i ≤ n → t ≤ n-i →
          Signal.diff (i+1) (bitsOf (full (n+1+1))) t = false := by
        intro t i
        induction i generalizing t with
        | zero =>
          intro h l
          have h1 : t < n+1+1 := by omega
          have h2 : t+1 < n+1+1 := by omega
          simp [Signal.diff,bitsOf,full,h1,h2]
        | succ i hi =>
          intro h l
          rw [Signal.diff]
          simp only [hi t (by omega) (by omega),hi (t+1) (by omega) (by omega),
            Bool.xor_self]
      rw [e,top_tail,← e,full_length,h 0 n (by omega) (by omega),ih (by omega)]
      simp [last,blank,List.replicate_succ]

end Shrink
end SerialTag32
