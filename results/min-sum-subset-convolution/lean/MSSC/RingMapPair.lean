import MSSC.SlicePair
import MSSC.RingMap

/-! Transform both batched inputs in separate buffer pairs. -/
namespace MSSC.RAM.Flow.SliceK

variable {p q r Q a b c d H W k w n R : Nat} {m : Mem} {f g : Nat → Int}

def pairMany (X : Kron.Matrix p r) (Y : Kron.Matrix q r) : Cmd :=
  .seq loadLeft (.seq (mapMany X) (.seq loadRight (mapMany Y)))

def pairManyCost (p q r n Q : Nat) := 2+(mapManyCost p r n Q+(4+mapManyCost q r n Q))

theorem pairMany_eval (X : Kron.Matrix p r) (Y : Kron.Matrix q r)
    (free : Quartet H W a b c d R) (xp : Q*(max p r)^n ≤ R) (yp : Q*(max q r)^n ≤ R)
    (args : Inputs a b c d n m) (posQ : 0 < Q) (copies : m 46 = Q)
    (p₀ : 0 < p) (q₀ : 0 < q)
    (hp : p ≤ 2^k) (hq : q ≤ 2^k) (hr : r ≤ 2^k)
    (hx : ∀ i j, (X i j).natAbs ≤ 2^k) (hy : ∀ i j, (Y i j).natAbs ≤ 2^k)
    (hf : BoundedTape (Q*p^n) w f) (hg : BoundedTape (Q*q^n) w g)
    (src : Tape a (Q*p^n) f m) (other : Tape c (Q*q^n) g m) (bits : 2*k*n+w+k+n+2 ≤ W) :
    ∃ t, Eval H W (pairMany X Y) m t (pairManyCost p q r n Q) ∧
      Head (front c d n) (front d c n) (Q*r^n) 0 q r t ∧
      t 31 = front a b n ∧ t 32 = front b a n ∧
      Tape (front a b n) (Q*r^n) (Kron.rotateAll X n Q f) t ∧
      Tape (front c d n) (Q*r^n) (Kron.rotateAll Y n Q g) t ∧
      t 46 = Q ∧ Kept a b c d R m t := by
  obtain ⟨z,o,sa,sb,sc,sd,len⟩ := args
  obtain ⟨u,load,base,dst,first⟩ := loadLeft_eval free.left z sa sb
  have small (j : Nat) (h : j < 10 ∨ 25 < j) : u j = m j := first j (by omega) (by omega)
  obtain ⟨v,left,lhead,ltape,vcopies,sv⟩ :=
    mapMany_eval X free.left xp ((small 2 (by decide)).trans z) ((small 3 (by decide)).trans o)
      base dst ((small 29 (by decide)).trans len) posQ ((small 46 (by decide)).trans copies)
      p₀ hp hr hx hf
      (fun i hi => (small _ (by have := free.left.src; omega)).trans (src i hi)) bits
  have keep : Saved a b R m v :=
    fun j hj l r => (sv j hj l r).trans (small j hj)
  have cv := (keep.header free.left (j:=28) (by decide) (by decide)).trans sc
  have dv := (keep.header free.left (j:=30) (by decide) (by decide)).trans sd
  have nv := (keep.header free.left (j:=29) (by decide) (by decide)).trans len
  obtain ⟨y,next,pa,pb,pc,pd,sy⟩ :=
    loadRight_eval (free.left.after n) free.right lhead.zero lhead.src lhead.dst cv dv
  have yu (j : Nat) (hj : j < 10 ∨ 32 < j) : y j = v j := sy j (by omega) (by omega)
    (by omega) (by omega)
  have gv := keep.array (free.across a c (.inl rfl) (.inl rfl)).flip
    (free.across b c (.inr rfl) (.inl rfl)).flip
    (input_cap yp) other
  obtain ⟨t,right,rhead,rtape,tcopies,st⟩ :=
    mapMany_eval Y free.right yp ((yu 2 (by decide)).trans lhead.zero)
      ((yu 3 (by decide)).trans lhead.one) pc pd
      ((sy 29 (by decide) (by decide) (by decide) (by decide)).trans nv)
      posQ ((yu 46 (by decide)).trans vcopies) q₀ hq hr hy hg
      (fun i hi => (yu _ (by have := free.right.src; omega)).trans (gv i hi)) bits
  refine ⟨_,load.seq (left.seq (next.seq right)),rhead,
    (st.header free.right (by decide) (by decide)).trans pa,
    (st.header free.right (by decide) (by decide)).trans pb,?_,rtape,tcopies,?_⟩
  · have either : front a b n = a ∨ front a b n = b := by have := front_cases a b n; omega
    apply st.array (free.across _ c either (.inl rfl)) (free.across _ d either (.inr rfl))
      (output_cap xp)
    intro j hj
    exact (yu _ (by have := (free.left.after n).src; omega)).trans (ltape j hj)
  · intro j hj clear
    obtain ⟨e₁,e₂,e₃,e₄⟩ := clear
    exact (st j (by omega) e₃ e₄).trans ((sy j (by omega) (by omega) (by omega) (by omega)).trans
      (keep j (by omega) e₁ e₂))


open Kron

theorem pairMany_copies_eval (X : Matrix p r) (Y : Matrix q r)
    (x : Fin Q → Word p n → Int) (y : Fin Q → Word q n → Int)
    (free : Quartet H W a b c d R) (xp : Q*(max p r)^n ≤ R) (yp : Q*(max q r)^n ≤ R)
    (args : Inputs a b c d n m) (posQ : 0 < Q) (copies : m 46 = Q)
    (p₀ : 0 < p) (q₀ : 0 < q)
    (hp : p ≤ 2^k) (hq : q ≤ 2^k) (hr : r ≤ 2^k)
    (hx : ∀ i j, (X i j).natAbs ≤ 2^k) (hy : ∀ i j, (Y i j).natAbs ≤ 2^k)
    (hf : ∀ i u, (x i u).natAbs ≤ 2^w) (hg : ∀ i u, (y i u).natAbs ≤ 2^w)
    (src : ∀ i u, m (a+(i.val*p^n+(index u).val)) = x i u)
    (other : ∀ i u, m (c+(i.val*q^n+(index u).val)) = y i u)
    (bits : 2*k*n+w+k+n+2 ≤ W) :
    ∃ t, Eval H W (pairMany X Y) m t (pairManyCost p q r n Q) ∧
      Head (front c d n) (front d c n) (Q*r^n) 0 q r t ∧
      t 31 = front a b n ∧ t 32 = front b a n ∧
      (∀ z i, t (front a b n+((index z).val*Q+i.val)) = act X (x i) z) ∧
      (∀ z i, t (front c d n+((index z).val*Q+i.val)) = act Y (y i) z) ∧
      t 46 = Q ∧ Kept a b c d R m t := by
  obtain ⟨t,ev,head,pa,pb,left,right,lenQ,save⟩ := pairMany_eval X Y free xp yp args posQ
    copies p₀ q₀ hp hq hr hx hy (bounded_copiesOf x hf) (bounded_copiesOf y hg)
    ((tape_copiesOf_iff x).mpr src) ((tape_copiesOf_iff y).mpr other) bits
  have valid (z : Word r n) (i : Fin Q) : (index z).val*Q+i.val < Q*r^n := by
    rw [Nat.mul_comm Q]
    exact column_lt (index z) i.isLt
  exact ⟨t,ev,head,pa,pb,
    fun z i => (left _ (valid z i)).trans (rotateAll_copiesOf X x z i),
    fun z i => (right _ (valid z i)).trans (rotateAll_copiesOf Y y z i),lenQ,save⟩

end MSSC.RAM.Flow.SliceK
