import MSSC.SliceRoute

/-! Evaluate the two input factors on disjoint pairs of buffers.
The two input alphabets may have different sizes. -/
namespace MSSC.RAM.Flow.SliceK

variable {p q r a b c d H W k w n R : Nat} {m t v : Mem} {f g : Nat → Int}


def Inputs (a b c d n : Nat) (m : Mem) :=
  m 2 = 0 ∧ m 3 = 1 ∧ m 26 = a ∧ m 27 = b ∧ m 28 = c ∧ m 30 = d ∧ m 29 = n

def Clear (a b c d R j : Nat) :=
  (j < a ∨ a+R ≤ j) ∧ (j < b ∨ b+R ≤ j) ∧ (j < c ∨ c+R ≤ j) ∧ (j < d ∨ d+R ≤ j)

def Kept (a b c d R : Nat) (m t : Mem) :=
  ∀ j, j < 10 ∨ 25 < j ∧ j ≠ 31 ∧ j ≠ 32 → Clear a b c d R j → t j = m j

theorem Quartet.low (h : Quartet H W a b c d R) {j : Nat} (hj : j < 64) :
    Clear a b c d R j := by
  have := h.left.src
  have := h.left.dst
  have := h.right.src
  have := h.right.dst
  unfold Clear
  omega

def pair (X : Kron.Matrix p r) (Y : Kron.Matrix q r) : Cmd :=
  .seq loadLeft (.seq (mapCmd X) (.seq loadRight (mapCmd Y)))

def pairCost (p q r n : Nat) := 2+(mapCost p r n+(4+mapCost q r n))

theorem pair_eval (X : Kron.Matrix p r) (Y : Kron.Matrix q r)
    (free : Quartet H W a b c d R) (xp : (max p r)^n ≤ R) (yp : (max q r)^n ≤ R)
    (args : Inputs a b c d n m) (p₀ : 0 < p) (q₀ : 0 < q)
    (hp : p ≤ 2^k) (hq : q ≤ 2^k) (hr : r ≤ 2^k)
    (hx : ∀ i j, (X i j).natAbs ≤ 2^k) (hy : ∀ i j, (Y i j).natAbs ≤ 2^k)
    (hf : BoundedTape (p^n) w f) (hg : BoundedTape (q^n) w g)
    (src : Tape a (p^n) f m) (other : Tape c (q^n) g m) (bits : 2*k*n+w+k+n+2 ≤ W) :
    ∃ t, Eval H W (pair X Y) m t (pairCost p q r n) ∧
      Head (front c d n) (front d c n) (r^n) 0 q r t ∧
      t 31 = front a b n ∧ t 32 = front b a n ∧
      Tape (front a b n) (r^n) (transform X n f) t ∧
      Tape (front c d n) (r^n) (transform Y n g) t ∧ Kept a b c d R m t := by
  obtain ⟨z,o,sa,sb,sc,sd,len⟩ := args
  obtain ⟨u,load,base,dst,first⟩ := loadLeft_eval free.left z sa sb
  have small (j : Nat) (h : j < 10 ∨ 25 < j) : u j = m j := first j (by omega) (by omega)
  obtain ⟨v,left,lhead,ltape,sv⟩ :=
    map_eval X free.left xp ((small 2 (by decide)).trans z) ((small 3 (by decide)).trans o)
      base dst ((small 29 (by decide)).trans len) p₀ hp hr hx hf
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
    (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_max_left ..) _) yp) other
  obtain ⟨t,right,rhead,rtape,st⟩ :=
    map_eval Y free.right yp ((yu 2 (by decide)).trans lhead.zero)
      ((yu 3 (by decide)).trans lhead.one) pc pd
      ((sy 29 (by decide) (by decide) (by decide) (by decide)).trans nv) q₀ hq hr hy hg
      (fun i hi => (yu _ (by have := free.right.src; omega)).trans (gv i hi)) bits
  refine ⟨_,load.seq (left.seq (next.seq right)),rhead,
    (st.header free.right (by decide) (by decide)).trans pa,
    (st.header free.right (by decide) (by decide)).trans pb,?_,rtape,?_⟩
  · have either : front a b n = a ∨ front a b n = b := by have := front_cases a b n; omega
    apply st.array (free.across _ c either (.inl rfl)) (free.across _ d either (.inr rfl))
      (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_max_right ..) _) xp)
    intro j hj
    exact (yu _ (by have := (free.left.after n).src; omega)).trans (ltape j hj)
  · intro j hj clear
    obtain ⟨e₁,e₂,e₃,e₄⟩ := clear
    exact (st j (by omega) e₃ e₄).trans ((sy j (by omega) (by omega) (by omega) (by omega)).trans
      (keep j (by omega) e₁ e₂))

end MSSC.RAM.Flow.SliceK
