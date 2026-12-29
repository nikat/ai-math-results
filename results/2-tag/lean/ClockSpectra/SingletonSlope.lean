import ClockSpectra.SingletonGcd

/-! Finite-depth slope obstruction for a source with one copy on each
stripe. Both lower generators now act by positive shifts. -/
namespace ClockSpectra.Singleton
open Same Opposite
variable {α : Type} {P : Table α} {X B C : α} {k : Nat} {l u : Bool → Nat}

structure Split (P : Table α) (X B C : α) (k : Nat) (l u : Bool → Nat)
    : Prop extends Base P X B C k where
  upper : ∀ x, sweep P (true ^^ x) (P X) = block P X C (l x) (u x)
  lower_pos : 0 < letters l u

private theorem codeT (i : Int) (n : Nat) (p : Mask) :
    ∃ k : Int, code false (T i p) n = code false p n + i + 2^n*k := by
  induction n generalizing i p with
  | zero => exact ⟨-i,by simp [code];omega⟩
  | succ n ih =>
    obtain ⟨x,q,rfl⟩ : ∃ x q, p = prepend x q := by
      refine ⟨p 0,shift p,?_⟩; funext j; cases j <;> rfl
    obtain ⟨k,hk⟩ := ih (carry i x) q
    refine ⟨k,?_⟩
    have aux (x : Bool) (p : Mask) : code false (prepend x p) (n+1) =
        (x.toNat : Int)+2*code false p n := by rw [code,Bool.false_xor];rfl
    rw [T_step,aux,aux,hk,Int.pow_succ]
    have hd : ((x ^^ digit i).toNat : Int) + 2*carry i x = x.toNat + i := by
      unfold carry digit
      cases x <;> by_cases h : i%2=1 <;> simp [h] <;> omega
    grind

private theorem slopeT (i : Int) : slope false (T i) 1 1 := by
  intro n p q
  obtain ⟨k,hk⟩ := codeT i n p
  obtain ⟨j,hj⟩ := codeT i n q
  exact ⟨k-j,by rw [hk,hj]; grind⟩

theorem Split.recursion (h : Split P X B C k l u) (x : Bool) (p : Mask) :
    op P true (P X) (prepend x p) = prepend (x ^^ parity (P X))
      (T (u x) (op P true (P X) (T (l x) p))) := by
  rw [op_step,h.upper,block,op_append,op_append,h.toBase.Ts,h.toBase.Ts];rfl

private theorem digit_identity (r x y : Bool) (l u : Bool → Nat) :
    denom l * ((((x ^^ r).toNat : Int) - (y ^^ r).toNat) + 2*((u x : Int)-u y)) =
    numer r u * (((x.toNat : Int)-y.toNat) - 2*((l x : Int)-l y)) := by
  cases x <;> cases y <;> cases r <;> simp [numer,denom] <;> grind

theorem Split.slopeX (h : Split P X B C k l u) :
    slope false (op P true (P X)) (numer (parity (P X)) u) (denom l) := by
  intro n
  induction n with
  | zero => exact fun _ _ => ⟨0,by simp [code]⟩
  | succ n ih =>
    intro p q
    obtain ⟨x,p,rfl⟩ : ∃ x v, p = prepend x v := by
      refine ⟨p 0,shift p,?_⟩; funext j; cases j <;> rfl
    obtain ⟨y,q,rfl⟩ : ∃ y v, q = prepend y v := by
      refine ⟨q 0,shift q,?_⟩; funext j; cases j <;> rfl
    let f := op P true (P X)
    obtain ⟨i,hi⟩ := codeT (u x) n (f (T (l x) p))
    obtain ⟨j,hj⟩ := codeT (u y) n (f (T (l y) q))
    obtain ⟨v,hv⟩ := codeT (l x) n p
    obtain ⟨w,hw⟩ := codeT (l y) n q
    obtain ⟨t,ht⟩ := ih (T (l x) p) (T (l y) q)
    refine ⟨t + numer (parity (P X)) u * (v-w) + denom l * (i-j),?_⟩
    have aux (x : Bool) (p : Mask) : code false (prepend x p) (n+1) =
        (x.toNat : Int)+2*code false p n := by rw [code,Bool.false_xor];rfl
    rw [h.recursion,h.recursion,aux,aux,aux,aux,hi,hj,Int.pow_succ]
    rw [hv,hw] at ht
    have hd := digit_identity (parity (P X)) x y l u
    unfold f at *
    grind


theorem Split.product_slope (h : Split P X B C k l u) (v : List α) :
    ∃ t : Nat, (X ∈ v → 0 < t) ∧ slope false (op P true (v.flatMap P))
      ((numer (parity (P X)) u)^t) ((denom l)^t) := by
  have hx : X ≠ C := by
    intro e
    subst X
    have he := h.upper false
    have el := congrArg List.length he
    rw [h.toBase.step,block_length,h.copy] at el
    simp at el
  have hb : X ≠ B := by
    intro e
    subst X
    have aux (n) : (shifts P C n).length = n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [shifts_succ,List.length_append,ih,h.copy];simp;omega
    have el := congrArg List.length (h.upper false)
    rw [block_length,h.lower,h.toBase.shift_step,aux,aux,h.copy] at el
    have := h.pos
    simp at el
    omega
  induction v with
  | nil =>
    refine ⟨0,by simp,?_⟩
    rw [List.flatMap_nil,op_nil,Int.pow_zero,Int.pow_zero];exact slope.id false
  | cons i v ih =>
    obtain ⟨t,hm,ht⟩ := ih
    rw [List.flatMap_cons,op_append]
    rcases h.cover i with rfl|rfl|rfl
    · refine ⟨t+1,by omega,?_⟩
      rw [Int.pow_succ,Int.pow_succ,Int.mul_comm _ (numer _ _),Int.mul_comm _ (denom _)]
      exact h.slopeX.comp ht
    · rw [h.toBase.TB]
      refine ⟨t,by simpa [hb] using hm,?_⟩
      have hu := (slopeT k).comp ht
      rw [Int.one_mul,Int.one_mul] at hu; exact hu
    · rw [h.toBase.TC]
      refine ⟨t,by simpa [hx] using hm,?_⟩
      have hu := (slopeT 1).comp ht
      rw [Int.one_mul,Int.one_mul] at hu; exact hu

theorem Split.unit_slope (h : Split P X B C k l u) (hn : nonzero P) :
    numer (parity (P X)) u = denom l ∨ condition (parity (P X)) l u := by
  obtain ⟨w,hw,hid⟩ := hn.some_id
  obtain ⟨t,hm,hs⟩ := h.product_slope w
  have pos := hm (h.toBase.identity_needs hw hid)
  have eq := hs.sign (token_op hid) 0
  simp only [zero,Bool.false_eq_true,ite_false] at eq
  have he := congrArg Int.natAbs eq
  rw [Int.natAbs_pow,Int.natAbs_pow] at he
  rw [← reflect_iff]
  exact Int.natAbs_eq_natAbs_iff.mp ((Nat.pow_left_inj (by omega : t ≠ 0)).mp he)

theorem Split.token_cases (h : Split P X B C k l u) {m : Mask} {n : Nat}
    (ht : TokenLength P m n) :
    m = zero ∨ (m = ones ∧ condition (parity (P X)) l u) := by
  obtain ⟨v,_,hv⟩ := ht
  obtain ⟨t,_,hs⟩ := h.product_slope v
  have ha := token_op hv
  have hz := Int.pow_ne_zero (m := t) (denom_ne l)
  have link (j : Nat) := hs.sign ha j
  have first := link 0
  cases hb : m 0
  · left
    simp only [hb,Bool.false_eq_true,ite_false] at first
    funext j
    have hj := link j
    cases e : m j
    · rfl
    · simp [e] at hj
      omega
  · right
    simp only [hb,ite_true] at first
    have ht' : t ≠ 0 := by rintro rfl; simp at first
    have eq := congrArg Int.natAbs first
    rw [Int.natAbs_neg,Int.natAbs_pow,Int.natAbs_pow] at eq
    have hneg := Int.natAbs_eq_natAbs_iff.mp ((Nat.pow_left_inj ht').mp eq)
    rw [← reflect_iff]
    refine ⟨?_,hneg.resolve_left (fun he => by rw [he] at first;omega)⟩
    funext j
    have hj := link j
    cases e : m j
    · simp [e] at hj
      omega
    · rfl

end ClockSpectra.Singleton
