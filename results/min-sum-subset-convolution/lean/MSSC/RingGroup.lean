import MSSC.RingJoin
import MSSC.RingWidth

/-! Tensor contraction over the signed residue ring, on the RAM.
The final output is always in the second main buffer. -/
namespace MSSC.RAM.Flow.RingK
open SliceK FoldK

variable {H W a b c d x y z v R V N Q i r k w u n : Nat} {m t : Mem}

variable {p q s : Nat} {f g : Nat → Int}

def group (u : Nat) (F : Kron.Factor p q s r) :=
  Cmd.seq (pairMany F.left F.right) (.seq (joinRows u) (mapMany F.out))

theorem group_eval (F : Kron.Factor p q s r)
    (room : Scratch H W x y z v V) (main : Quartet H W a b c d R)
    (ax : v+2*V ≤ a) (bx : v+2*V ≤ b) (cx : v+2*V ≤ c) (dx : v+2*V ≤ d)
    (cap : Q*volume p q s r n ≤ R) (space : block u Q ≤ V)
    (ptr : Pointers x y z v m) (args : Inputs a b c d n m) (len : m 46 = Q)
    (p₀ : 0 < p) (q₀ : 0 < q) (r₀ : 0 < r) (pos : 0 < Q) (digit : 0 < u)
    (hf : BoundedTape (Q*p^n) w f) (hg : BoundedTape (Q*q^n) w g)
    (src : Tape a (Q*p^n) f m) (other : Tape c (Q*q^n) g m)
    (dim : Cyclic.size (2^u) ≤ 2^k) (fits : Q ≤ 2^k)
    (bits : groupWidth F.widthConstant n u Q k w ≤ W) :
    ∃ t l, l ≤ groupCost p q s r n Q u k ∧ Eval H W (group u F) m t l ∧
      Tape b (Q*s^n) (Kron.rotateAll F.out n Q
        (inter Q (r^n) (Kron.rotateAll F.left n Q f) (Kron.rotateAll F.right n Q g))) t ∧
      (∀ j, protectedCell j → Outside x v V j → Clear a b c d R j → t j = m j) := by
  obtain ⟨hp,hq,hs,hr,hx,hy,hz⟩ := F.widthConstant_spec
  obtain ⟨width,data⟩ := Nat.max_le.mp bits
  rw [Nat.mul_assoc 6] at data
  unfold volume at cap
  have xp : Q*(max p r)^n ≤ R :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) cap
  have yp : Q*(max q r)^n ≤ R :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) cap
  have zp : Q*(max r s)^n ≤ R :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) cap
  have rp := output_cap xp
  obtain ⟨t₁,first,state,lhs,spare,left,right,count,kept⟩ :=
    pairMany_eval F.left F.right main xp yp args pos len p₀ q₀ hp hq hr hx hy hf hg src other
      (by rw [Nat.mul_assoc 2]; omega)
  have lv := room.low.2.2
  have reg (j : Nat) (hj : 32 < j ∧ j < 80) : t₁ j = m j :=
    kept j (by omega) (by unfold Clear; omega)
  have saved : Pointers x y z v t₁ :=
    ⟨(reg _ (by decide)).trans ptr.1,(reg _ (by decide)).trans ptr.2.1,
      (reg _ (by decide)).trans ptr.2.2.1,(reg _ (by decide)).trans ptr.2.2.2⟩
  have power := (kept 29 (by decide) (main.low (by decide))).trans args.2.2.2.2.2.2
  have hn : Data W (n : Int) := Nat.le_trans
    (Nat.add_le_add_right (Nat.log2_le_self n) 2) (by omega)
  have pair₁ := front_cases a b n
  have pair₂ := front_cases c d n
  have layout : Panel H W (front a b n) (front b a n) (front c d n) R (v+2*V) :=
    ⟨main.left.after n,(main.across _ _ (by omega) (by omega)).flip,by omega,by omega,by omega⟩
  obtain ⟨t₂,l,time,work,zero,one,base,dst,power',len',prod,frame⟩ :=
    joinRows_eval room layout rp space pos digit (Nat.pow_pos r₀) saved state.zero lhs spare
      state.src power count state.count (Kron.rotateAll_bound F.left f n Q hp hx hf)
      (Kron.rotateAll_bound F.right g n Q hq hy hg) left right dim fits width hn
  obtain ⟨t,last,_,out,_,keep⟩ :=
    mapMany_eval F.out layout.left.flip zp zero one base dst power' pos len' r₀ hr hs hz
      (inter_rotated_bound F fits hf hg) prod
      (by rw [Nat.mul_assoc 2]; omega)
  rw [front_twice] at out
  refine ⟨_,_,?_,first.seq (work.seq last),out,?_⟩
  · unfold groupCost
    omega
  · intro j hj free clear
    have off₁ := front_away j a b R n clear.1 clear.2.1
    have off₂ := front_away j b a R n clear.2.1 clear.1
    have good := hj.1
    unfold reserved at good
    exact (keep j (by omega) off₂ off₁).trans
      ((frame j hj free (by omega)).trans (kept j (by omega) clear))

end MSSC.RAM.Flow.RingK
