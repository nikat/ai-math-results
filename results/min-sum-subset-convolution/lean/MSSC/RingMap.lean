import MSSC.SliceTransform

/-! Batched tensor powers. Register 46 holds the number of copies.
Each input copy is contiguous. After the last sweep the entries of
all copies for a fixed output word are contiguous. -/
namespace MSSC.RAM.Flow.SliceK

variable {p q Q a b H W k w n R : Nat} {m : Mem} {f : Nat → Int}

def mapMany (M : Kron.Matrix p q) : Cmd :=
  .seq (init p q) (.seq (.op (.mul 22 22 46)) (power M))

def mapManyCost (p q n Q : Nat) := 4*n+6+(1+powerCost p q n Q)

theorem mapMany_eval (M : Kron.Matrix p q)
    (free : Buffers H W a b R) (cap : Q*(max p q)^n ≤ R)
    (zero : m 2 = 0) (one : m 3 = 1) (base : m 20 = a) (dst : m 21 = b) (len : m 29 = n)
    (posQ : 0 < Q) (copies : m 46 = Q)
    (pos : 0 < p) (hp : p ≤ 2^k) (hq : q ≤ 2^k) (hc : ∀ i j, (M i j).natAbs ≤ 2^k)
    (hv : BoundedTape (Q*p^n) w f) (src : Tape a (Q*p^n) f m)
    (bits : 2*k*n+w+k+n+2 ≤ W) :
    ∃ t, Eval H W (mapMany M) m t (mapManyCost p q n Q) ∧
      Head (front a b n) (front b a n) (Q*q^n) 0 p q t ∧
      Tape (front a b n) (Q*q^n) (Kron.rotateAll M n Q f) t ∧
      t 46 = Q ∧ Saved a b R m t := by
  have high := input_cap cap
  have small := Nat.le_mul_of_pos_left (p^n) posQ
  obtain ⟨u,start,head,same⟩ := init_eval zero one base dst len pos hp hq
    (free.last.down (by omega)) free.src (by omega)
  have reg := free.last.down (j:=46) (by have := free.src; omega)
  have count := free.last.down (j:=Q*p^n) (by omega)
  have mul := Eval.binary .mul (m:=u) (reg.down (j:=22) (by decide)) (reg.down (j:=22) (by decide))
    reg count.data (by rw [Bin.apply,head.count,same 46 (by decide),copies,Nat.mul_comm Q,
      Int.natCast_mul])
  let v := write u 22 (Q*p^n : Nat)
  have fixed (j : Nat) (hj : j < 22 ∨ 25 < j) : v j = m j :=
    (write_other (by omega) _ _).trans (same _ hj)
  have next : Head a b (Q*p^n) n p q v :=
    ⟨(fixed 2 (by decide)).trans zero,(fixed 3 (by decide)).trans one,
      (fixed 20 (by decide)).trans base,(fixed 21 (by decide)).trans dst,write_same ..,
      (write_other (by decide) _ _).trans head.left,
      (write_other (by decide) _ _).trans head.cols,
      (write_other (by decide) _ _).trans head.rows⟩
  have data : Tape a (Q*p^n) f v :=
    fun j hj => (fixed _ (by have := free.src; omega)).trans (src j hj)
  obtain ⟨t,run,ht,out,keep⟩ := power_eval (M:=M) free cap pos hp hc hv (by omega)
    data next (by omega)
  have save : Saved a b R m t := fun j hj x y =>
    (keep j hj x y).trans (fixed _ (by omega))
  exact ⟨t,start.seq (mul.seq run),ht,out,
    (save.header free (by decide) (by decide)).trans copies,save⟩

theorem mapManyCost_le (pos : 0 < p) (cap : Q*(max p q)^n ≤ R) :
    mapManyCost p q n Q ≤ n*(R*(q*(6*p+3)+6)+17)+8 := by
  have h := powerCost_le cap pos
  unfold mapManyCost
  rw [Nat.mul_add] at h
  rw [Nat.mul_add]
  omega

open Kron

def copiesOf (x : Fin Q → Word p n → Int) (j : Nat) : Int :=
  if h : j / p^n < Q then
    if l : j % p^n < p^n then x ⟨j / p^n,h⟩ (unindex ⟨j % p^n,l⟩) else 0
  else 0

theorem copiesOf_get (x : Fin Q → Word p n → Int) (i : Fin Q) (u : Word p n) :
    copiesOf x (i.val*p^n+(index u).val) = x i u := by
  have lt := (index u).isLt
  have pos : 0 < p^n := by omega
  rw [Nat.mul_comm i.val]
  simp [copiesOf,Nat.mul_add_div pos,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,
    i.isLt,lt,unindex_index]

private theorem copiesOf_cover {j : Nat} (h : j < Q*p^n) :
    ∃ i : Fin Q, ∃ u : Word p n, j = i.val*p^n+(index u).val := by
  have pos := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le j) h)
  refine ⟨⟨j/p^n,(Nat.div_lt_iff_lt_mul pos).mpr h⟩,unindex ⟨j%p^n,Nat.mod_lt _ pos⟩,?_⟩
  rw [index_unindex,Nat.mul_comm]
  exact (Nat.div_add_mod _ _).symm

theorem tape_copiesOf_iff (x : Fin Q → Word p n → Int) :
    Tape a (Q*p^n) (copiesOf x) m ↔
      ∀ i u, m (a+(i.val*p^n+(index u).val)) = x i u := by
  constructor
  · intro h i u
    exact (h _ (column_lt i (index u).isLt)).trans (copiesOf_get x i u)
  · intro h j hj
    obtain ⟨i,u,rfl⟩ := copiesOf_cover hj
    rw [copiesOf_get,h]

theorem bounded_copiesOf (x : Fin Q → Word p n → Int) (h : ∀ i u, (x i u).natAbs ≤ 2^w) :
    BoundedTape (Q*p^n) w (copiesOf x) := by
  intro j hj
  obtain ⟨i,u,rfl⟩ := copiesOf_cover hj
  rw [copiesOf_get]
  exact h i u

theorem rotateAll_copiesOf (M : Matrix p q) (x : Fin Q → Word p n → Int)
    (y : Word q n) (i : Fin Q) :
    rotateAll M n Q (copiesOf x) ((index y).val*Q+i.val) = act M (x i) y := by
  rw [rotateAll_eq M _ y i.isLt]
  simp only [copiesOf_get]

theorem mapMany_copies_eval (M : Matrix p q) (x : Fin Q → Word p n → Int)
    (free : Buffers H W a b R) (cap : Q*(max p q)^n ≤ R)
    (zero : m 2 = 0) (one : m 3 = 1) (base : m 20 = a) (dst : m 21 = b) (len : m 29 = n)
    (posQ : 0 < Q) (copies : m 46 = Q)
    (pos : 0 < p) (hp : p ≤ 2^k) (hq : q ≤ 2^k) (hc : ∀ i j, (M i j).natAbs ≤ 2^k)
    (hv : ∀ i u, (x i u).natAbs ≤ 2^w)
    (src : ∀ i u, m (a+(i.val*p^n+(index u).val)) = x i u)
    (bits : 2*k*n+w+k+n+2 ≤ W) :
    ∃ t, Eval H W (mapMany M) m t (mapManyCost p q n Q) ∧
      Head (front a b n) (front b a n) (Q*q^n) 0 p q t ∧
      (∀ y i, t (front a b n+((index y).val*Q+i.val)) = act M (x i) y) ∧
      t 46 = Q ∧ Saved a b R m t := by
  obtain ⟨t,ev,head,out,lenQ,save⟩ := mapMany_eval M free cap zero one base dst len posQ
    copies pos hp hq hc (bounded_copiesOf x hv) ((tape_copiesOf_iff x).mpr src) bits
  refine ⟨_,ev,head,?_,lenQ,save⟩
  intro y i
  exact (out _ (by rw [Nat.mul_comm Q]; exact column_lt (index y) i.isLt)).trans
    (rotateAll_copiesOf M x y i)

end MSSC.RAM.Flow.SliceK
