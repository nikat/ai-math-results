import ClockSpectra.GeneralReflectSlope

/-! Affine character of every positive token word. The invariant is proved at
each depth before passing to the slope of the entire word. -/
namespace ClockSpectra.Opposite

variable {α : Type} {P : Table α} {X Y E : α} {s : Bool} {l u : Bool → Nat}

private theorem act_empty (P : Table α) (p : Mask) : action P [] p = p := by
  funext j
  simp [action]

theorem code_step (P : Table α) (s : Bool) (w : List α) (p : Mask) (n : Nat) :
    code s (action P w p) (n+1) =
      (((s ^^ p 0) ^^ parity w).toNat : Int) +
        2*code s (action P (sweep P (s ^^ (s ^^ p 0)) w) (shift p)) n := by
  have h : shift (action P w p) = action P (sweep P (p 0) w) (shift p) := by
    funext j; simp only [shift,action,run_history]
  rw [code,h]
  rw [show action P w p 0 = (p 0 ^^ parity w) from rfl]
  simp

theorem Profile.lower_code (h : Profile P X Y E s l u) (n : Nat) (p : Mask) :
    ∃ k : Int, code s (action P (P Y) p) n = code s p n + 1 + 2^n*k := by
  induction n generalizing p with
  | zero => exact ⟨-1,by simp [code]⟩
  | succ n ih =>
    rw [code_step,h.lower,h.odd,code]
    cases hx : s ^^ p 0
    · exact ⟨0,by simp [act_empty,Int.add_comm]⟩
    · obtain ⟨k,hk⟩ := ih (shift p)
      refine ⟨k,?_⟩
      simp only [Bool.true_xor,Bool.not_true,Bool.toNat_true,Bool.toNat_false,
        Int.ofNat_zero,Int.ofNat_one,ite_true,hk,Int.pow_succ]
      grind

theorem Profile.shift_code (h : Profile P X Y E s l u) (n i : Nat) (p : Mask) :
    ∃ k : Int, code s (action P (shifts P Y i) p) n = code s p n + i + 2^n*k := by
  induction i generalizing p with
  | zero => exact ⟨0,by simp [shifts,act_empty]⟩
  | succ i ih =>
    rw [shifts_succ,action_append]
    obtain ⟨k,hk⟩ := h.lower_code n p
    obtain ⟨j,hj⟩ := ih (action P (P Y) p)
    refine ⟨k+j,?_⟩
    rw [hj,hk,show ((i+1 : Nat) : Int) = (i : Int)+1 by omega]
    grind

theorem Profile.slopeY (h : Profile P X Y E s l u) : slope s (action P (P Y)) 1 1 := by
  intro n p q
  obtain ⟨k,hk⟩ := h.lower_code n p
  obtain ⟨j,hj⟩ := h.lower_code n q
  exact ⟨k-j,by rw [hk,hj]; grind⟩

def numer (r : Bool) (u : Bool → Nat) : Int :=
  1 - 2*r.toNat + 2*((u true : Int)-u false)

def denom (l : Bool → Nat) : Int :=
  1 + 2*((l false : Int)-l true)

theorem denom_ne (l : Bool → Nat) : denom l ≠ 0 := by unfold denom; omega

theorem reflect_iff (l u : Bool → Nat) (r : Bool) :
    numer r u = -denom l ↔ condition r l u := by
  unfold numer denom condition
  omega

private theorem digit_identity (r x y : Bool) (l u : Bool → Nat) :
    denom l * ((((x ^^ r).toNat : Int) - (y ^^ r).toNat) + 2*((u x : Int)-u y)) =
    numer r u * (((x.toNat : Int)-y.toNat) - 2*((l x : Int)-l y)) := by
  cases x <;> cases y <;> cases r <;> simp [numer,denom] <;> grind


theorem Profile.slopeX (h : Profile P X Y E s l u) :
    slope s (action P (P X)) (numer (parity (P X)) u) (denom l) := by
  intro n
  induction n with
  | zero => exact fun _ _ => ⟨0,by simp [code]⟩
  | succ n ih =>
    intro p q
    let x := s ^^ p 0
    let y := s ^^ q 0
    let left (z : Bool) (w : Mask) := action P (shifts P Y (l z)) (shift w)
    have hs (z : Bool) (w : Mask) :
        ∃ k : Int, code s (action P (block P X Y (l z) (u z)) (shift w)) n =
          code s (action P (P X) (left z w)) n + (u z : Int) + 2^n*k := by
      rw [block,action_append,action_append]
      exact h.shift_code _ _ _
    obtain ⟨i,hi⟩ := hs x p
    obtain ⟨j,hj⟩ := hs y q
    obtain ⟨v,hv⟩ := h.shift_code n (l x) (shift p)
    obtain ⟨w,hw⟩ := h.shift_code n (l y) (shift q)
    obtain ⟨k,hk⟩ := ih (left x p) (left y q)
    refine ⟨k + numer (parity (P X)) u * (v-w) + denom l * (i-j),?_⟩
    rw [code_step,code_step,h.upper,h.upper,hi,hj,code,code,Int.pow_succ]
    unfold left at hk
    rw [hv,hw] at hk
    have hd := digit_identity (parity (P X)) x y l u
    unfold left x y at *
    grind

theorem Profile.product_slope (h : Profile P X Y E s l u) (v : List α) :
    ∃ t : Nat, slope s (action P (v.flatMap P))
      ((numer (parity (P X)) u)^t) ((denom l)^t) := by
  induction v with
  | nil =>
    refine ⟨0,?_⟩
    simpa [funext (act_empty P)] using slope.id s
  | cons i v ih =>
    obtain ⟨t,ht⟩ := ih
    rw [List.flatMap_cons,funext (action_append P (P i) (v.flatMap P))]
    rcases h.cover i with rfl|rfl|rfl
    · refine ⟨t+1,?_⟩
      rw [Int.pow_succ,Int.pow_succ,Int.mul_comm _ (numer _ _),Int.mul_comm _ (denom _)]
      exact h.slopeX.comp ht
    · exact ⟨t,by simpa using h.slopeY.comp ht⟩
    · rw [h.erase]
      simpa [act_empty] using (show ∃ n : Nat, slope s (action P (v.flatMap P))
        (numer (parity (P X)) u ^ n) (denom l ^ n) from ⟨t,ht⟩)


private theorem negative (a d : Int) (hd : d ≠ 0) (t : Nat)
    (ht : a^t = -(d^t)) : a = -d := by
  have ht' : t ≠ 0 := by rintro rfl; simp at ht
  have eq := congrArg Int.natAbs ht
  rw [Int.natAbs_neg,Int.natAbs_pow,Int.natAbs_pow] at eq
  rcases Int.natAbs_eq_natAbs_iff.mp ((Nat.pow_left_inj ht').mp eq) with rfl|h
  · have := Int.pow_ne_zero (m := t) hd
    omega
  · exact h

theorem Profile.token_cases (h : Profile P X Y E s l u) {m : Mask} {n : Nat}
    (ht : TokenLength P m n) :
    m = zero ∨ (m = ones ∧ condition (parity (P X)) l u) := by
  obtain ⟨v,_,hv⟩ := ht
  obtain ⟨t,hs⟩ := h.product_slope v
  have ha := (stream_iff.mp hv).2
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
    refine ⟨?_,(reflect_iff ..).mp (negative _ _ (denom_ne l) t first)⟩
    funext j
    have hj := link j
    cases e : m j
    · simp [e] at hj
      omega
    · rfl

end ClockSpectra.Opposite
