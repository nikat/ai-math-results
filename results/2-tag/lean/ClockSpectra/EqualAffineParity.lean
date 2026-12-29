import ClockSpectra.EqualAffineLevel

/-! For fixed source count the first exceptional slope fixes the
parity of the number of second-source tokens. Applying this fact to
siblings and their children gives the stronger mod-four restriction. -/
namespace ClockSpectra.EqualAffine
open Same Opposite AffineThree

theorem odd_factor {x y : Int} (hx : x%2 = 1) (hy : y%2 = 1) (t : Nat) :
    ∃ u : Int, x^t - y^t = (x-y)*u ∧ u%2 = (t:Int)%2 := by
  induction t with
  | zero => exact ⟨0,by simp,rfl⟩
  | succ t ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨x*u+y^t,?_,?_⟩
    · rw [Int.pow_succ,Int.pow_succ]; grind
    · have hv := odd_power hy t
      have hm := Int.mul_emod x u 2
      rw [hx,Int.one_mul] at hm
      omega

theorem code_difference (m : Mask) (n : Nat) :
    code false (add pulse m) (n+1) - code false (add zero m) (n+1) =
      if m 0 then -1 else 1 := by
  have he : shift (add pulse m) = shift (add zero m) := by
    funext i;simp [shift,add,pulse,zero,prepend]
  rw [code,code,he]
  cases h : m 0 <;> simp [add,zero,pulse,prepend,h] <;> omega

theorem code_pair (n : Nat) : code false pulse (n+1) - code false zero (n+1) = 1 := by
  have he := code_difference zero n
  have h (m : Mask) : add m zero = m := by funext j;simp [add,zero]
  rw [h,h] at he; exact he

variable {P : Rules} {n : Nat} {w u : W} {m : Mask}

abbrev IdWord (P : Rules) (w : W) := Realizes P (w.flatMap P) zero

theorem Level.equation (h : Level P n) (hw : Realizes P (w.flatMap P) m) :
    ∃ k : Int, (if m 0 then -1 else 1) * D P ^ arity w =
      num P ^ arity w + half n * (w.count 2 : Int) + half n * 2 * k := by
  obtain ⟨k,hk⟩ := h.product w pulse zero
  rw [Singleton.token_op hw,Singleton.token_op hw,code_difference,code_pair,
    Int.mul_one,Int.mul_comm] at hk
  exact ⟨k,hk⟩

theorem Level.identity_eq (h : Level P n) (hw : IdWord P w) :
    ∃ k : Int, D P ^ arity w =
      num P ^ arity w + half n * (w.count 2 : Int) + half n * 2 * k := by
  simpa [zero] using h.equation hw

theorem Level.root_even (h : Level P n) (hw : Realizes P (w.flatMap P) m) :
    m 0 = false ↔ arity w % 2 = 0 := by
  obtain ⟨k,hk⟩ := h.equation hw
  obtain ⟨u,hu,he⟩ := odd_factor h.odd h.den (arity w)
  have ha := odd_power h.den (arity w)
  have hb : delta P = 1+2*(delta P/2) := by have := h.diff;omega
  have hh : num P ^ arity w =
      D P ^ arity w + 2*u+4*(delta P/2*u) := by
    unfold num at hu ⊢; grind
  rw [half_four,Int.mul_assoc,Int.mul_assoc,Int.mul_assoc] at hk
  cases e : m 0 <;> simp [e] at hk ⊢ <;> omega

theorem Level.fixed (h : Level P n) (hw : IdWord P w) (hu : IdWord P u)
    (he : arity w = arity u) : w.count 2 % 2 = u.count 2 % 2 := by
  obtain ⟨k,hk⟩ := h.identity_eq hw
  obtain ⟨l,hl⟩ := h.identity_eq hu
  rw [he] at hk
  have hv := Int.eq_of_mul_eq_mul_left (half_ne n)
    (show half n * ((w.count 2:Int)+2*k) = half n * ((u.count 2:Int)+2*l) by grind)
  omega

theorem Layout.count_second (h : Layout P) (w : W) : (w.flatMap P).count 2 = arity w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have ha : arity (i::w) = arity [i] + arity w := arity_cat [i] w
    rw [List.flatMap_cons,List.count_append,ih,ha]
    rcases (by decide : ∀ i : L, i = 0 ∨ ∃ r, i = letter r) i with rfl|⟨r,rfl⟩
    · rw [h.copy];rfl
    have hc (c : Bool) := congrArg (List.count 2) (h.shape r c)
    have hc0 := hc false
    have hc1 := hc true
    simp [part,pieces,letter,List.count_replicate,h.flip] at hc0 hc1
    have hh := Binary.count_stripe 2 (P (letter r))
    have he : arity [letter r] = 1 := by cases r <;> rfl
    rw [← hh,he]
    unfold row at hc0 hc1
    cases e : bit P r false <;> simp [e] at hc0 hc1 <;> omega

theorem Layout.expansion (h : Layout P) (w : W) :
    ((w.flatMap P).length : Int) = w.length + (1+offset P false)*arity w -
      delta P*(w.count 2 : Int) := by
  induction w with
  | nil => simp [arity]
  | cons i w ih =>
    have ha : arity (i::w) = arity [i] + arity w := arity_cat [i] w
    rw [List.flatMap_cons,List.length_append,Int.natCast_add,ih,ha,List.length_cons]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · rw [h.copy,show arity [0] = 0 from rfl];simp;grind
    · rw [show arity [1] = 1 from rfl]
      simp [offset,row,letter];grind
    · rw [show arity [2] = 1 from rfl]
      simp [delta,offset,row,letter];grind

theorem section_id (hw : IdWord P w) (x : Bool) : IdWord P (child P w x) := by
  unfold IdWord child
  rw [← sweep_stripe]; exact realizes_step hw x

theorem Layout.child_length (h : Layout P) (hw : IdWord P w) (x : Bool) :
    2*((child P w x).length : Int) =
      w.length + (1+offset P false)*arity w - delta P*(w.count 2 : Int) := by
  rw [← h.expansion]
  have hp : parity (w.flatMap P) = false := hw.2 []
  simp [parity,-List.length_flatMap] at hp
  have hs := stripe_lengths (w.flatMap P)
  unfold child
  cases x <;> omega

theorem Level.length_parity (h : Level P n) (hw : IdWord P w) :
    w.length % 2 = w.count 2 % 2 := by
  have ht := (h.root_even hw).mp rfl
  have hc := h.child_length hw false
  have he : delta P = 1+2*(delta P/2) := by have := h.diff;omega
  have he' : (arity w : Int) = 2*((arity w : Int)/2) := by omega
  rw [he,he',Int.mul_left_comm,Int.add_mul 1 (2 * _),Int.mul_assoc,Int.one_mul] at hc
  omega

theorem Level.same_length_parity (h : Level P n) (hw : IdWord P w) (hu : IdWord P u)
    (he : arity w = arity u) : w.length % 2 = u.length % 2 := by
  rw [h.length_parity hw,h.length_parity hu]
  exact h.fixed hw hu he

theorem Level.balance (h : Level P n) (hw : IdWord P w) :
    arity w % 4 = 2 * (w.count 2 % 2) := by
  let v := child P w false
  let u := child P w true
  have hv := section_id hw false
  have hu := section_id hw true
  have av : arity v = arity w := h.arity_child _ _
  have au : arity u = arity w := h.arity_child _ _
  have hs := h.fixed hv hw av
  have hs' := h.same_length_parity (section_id hv false) (section_id hu false)
    ((h.arity_child _ _).trans ((av.trans au.symm).trans (h.arity_child _ _).symm))
  have he : v.count 2 + u.count 2 = arity w :=
    (Binary.count_stripe 2 (w.flatMap P)).trans (h.count_second w)
  have hl : v.length = u.length := by
    have hf := h.child_length hw false
    have ht := h.child_length hw true
    unfold v u;omega
  have hl' : 2*((child P v false).length : Int) - 2*((child P u false).length : Int) =
      delta P*((u.count 2:Int)-v.count 2) := by
    rw [h.child_length hv,h.child_length hu,hl,av,au];grind
  have ht := (h.root_even hw).mp rfl
  have he' : delta P = 1+2*(delta P/2) := by have := h.diff;omega
  have hg : (u.count 2:Int)-v.count 2 = 2*(((u.count 2:Int)-v.count 2)/2) := by omega
  rw [he',Int.add_mul,Int.one_mul,Int.mul_assoc] at hl'
  rw [hg,Int.mul_left_comm (delta P/2) 2,← Int.mul_assoc] at hl'
  unfold v u at *
  omega

end ClockSpectra.EqualAffine
