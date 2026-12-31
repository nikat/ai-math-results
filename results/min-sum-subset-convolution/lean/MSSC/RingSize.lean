import MSSC.FoldCore
import MSSC.SliceInit

/-! Compute the two capacities for a contraction. Register 68 saves
the tensor power while the cyclic setup computes its digit count. -/
namespace MSSC.RAM.Flow.RingK

open FoldK SliceK

variable {H W p q s r x u n Q k c V B : Nat} {m : Mem}

private def beginSize (u : Nat) : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.add 68 29 2)) (setup u))

private def endSize (B : Nat) : Cmd :=
  .seq (.op (.add 47 48 2))
  (.seq (.op (.add 29 68 2))
  (.seq (.op (.add 20 49 2))
  (.seq (.op (.add 21 49 2))
  (.seq (SliceK.init B B) (.op (.mul 48 46 22))))))

def sizeCmd (u p q s r : Nat) := Cmd.seq (beginSize u) (endSize (max p (max q (max s r))))

def sizeWidth (k c n : Nat) := max (10*(k+1)*(k+1)+100) (c+n+2)

def sizeCost (k n : Nat) := 20*k+4*n+100

abbrev sizeSafe (j : Nat) :=
  j < 2 ∨ (4 ≤ j ∧ j < 10) ∨ j = 46 ∨ (49 ≤ j ∧ j < 64) ∨ 80 ≤ j

private theorem beginSize_eval
    (len : m 29 = n) (modulus : m 46 = Q)
    (pos : 0 < Q) (digit : 0 < u) (fits : Q ≤ 2^k) (dim : Cyclic.size (2^u) ≤ 2^k)
    (regs : Addr H W 68) (bits : 10*(k+1)*(k+1)+100 ≤ W) (saved : Data W (n : Int)) :
    ∃ t l, l ≤ 20*k+52 ∧ Eval H W (beginSize u) m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 68 = n ∧ t 48 = ↑(block u Q) ∧
      (∀ j, sizeSafe j → t j = m j) := by
  let a := write m 2 0
  let b := write a 68 n
  have zero : Addr H W 2 := regs.down (by decide)
  have e₁ : Eval H W (.op (.literal 2 0)) m a 1 :=
    .op (.literal zero (regs.down (j:=0) (by decide)).data)
  have e₂ := Eval.binary .add (m:=a) regs (regs.down (j:=29) (by decide)) zero saved
    (by simp [Bin.apply,a,write,len])
  obtain ⟨t,l,cost,run,z,o,_,_,cap,frame⟩ :=
    setup_eval (m:=b) digit pos (by simp [b,a,write,modulus]) fits dim
      (regs.down (by decide)) bits
  refine ⟨_,_,?_,e₁.seq (e₂.seq run),z,o,(frame 68 (by decide)).trans (write_same ..),cap,?_⟩
  · omega
  · intro j hj
    unfold sizeSafe at hj
    rw [frame _ (by omega)]
    simp [b,a,write,show j ≠ 68 by omega,show j ≠ 2 by omega]

private theorem endSize_eval (zero : m 2 = 0) (one : m 3 = 1)
    (base : m 49 = x) (len : m 68 = n) (modulus : m 46 = Q) (cap : m 48 = V)
    (pos : 0 < Q) (hp : 0 < B) (dimension : B ≤ 2^c)
    (start : 80 ≤ x) (last : Addr H W (x+8*V+8*(Q*B^n))) (bits : c+n+2 ≤ W) :
    ∃ t, Eval H W (endSize B) m t (4*n+11) ∧
      t 47 = V ∧ t 48 = ↑(Q*B^n : Nat) ∧ t 29 = n ∧
      (∀ j, sizeSafe j → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 68) : Addr H W j := last.down (by omega)
  have dn : Data W (n : Int) :=
    Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self n) 2) (by omega)
  have dx := (last.down (j:=x) (by omega)).data
  have dv := (last.down (j:=V) (by omega)).data
  have dr := (last.down (j:=Q*B^n) (by omega)).data
  have fits : B^n ≤ Q*B^n := Nat.le_mul_of_pos_left _ pos
  let a := write m 47 V
  let b := write a 29 n
  let d := write b 20 x
  let e := write d 21 x
  have e₁ := Eval.binary .add (m:=m) (reg 47 (by decide)) (reg 48 (by decide))
    (reg 2 (by decide)) dv (by simp [Bin.apply,cap,zero])
  have e₂ := Eval.binary .add (m:=a) (reg 29 (by decide)) (reg 68 (by decide))
    (reg 2 (by decide)) dn (by simp [Bin.apply,a,write,len,zero])
  have e₃ := Eval.binary .add (m:=b) (reg 20 (by decide)) (reg 49 (by decide))
    (reg 2 (by decide)) dx (by simp [Bin.apply,b,a,write,base,zero])
  have e₄ := Eval.binary .add (m:=d) (reg 21 (by decide)) (reg 49 (by decide))
    (reg 2 (by decide)) dx (by simp [Bin.apply,d,b,a,write,base,zero])
  obtain ⟨t,run,head,same⟩ := init_eval (m:=e) (s:=x) (d:=x) (n:=n)
    (by simp [e,d,b,a,write,zero]) (by simp [e,d,b,a,write,one])
    (by simp [e,d,write]) (write_same ..) (by simp [e,d,b,write]) hp dimension dimension
    (last.down (by omega)) (by omega) bits
  have keep (j : Nat) (hj : sizeSafe j) : t j = m j := by
    unfold sizeSafe at hj
    rw [same _ (by omega)]
    simp [e,d,b,a,write,show j ≠ 21 by omega,show j ≠ 20 by omega,
      show j ≠ 29 by omega,show j ≠ 47 by omega]
  have e₅ := Eval.binary .mul (m:=t) (reg 48 (by decide)) (reg 46 (by decide))
    (reg 22 (by decide)) dr
    (by rw [Bin.apply,keep 46 (by decide),modulus,head.count,Int.natCast_mul])
  rw [show 4*n+11 = 1+(1+(1+(1+(4*n+6+1)))) by omega]
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (run.seq e₅)))),?_,write_same ..,?_,?_⟩
  · rw [write_other (by decide),same 47 (by decide)]
    simp [e,d,b,a,write]
  · rw [write_other (by decide),same 29 (by decide)]
    simp [e,d,b,write]
  · intro j hj
    have h : j ≠ 48 := by unfold sizeSafe at hj; omega
    exact (write_other h _ _).trans (keep j hj)

theorem size_eval (base : m 49 = x) (len : m 29 = n) (modulus : m 46 = Q)
    (pos : 0 < Q) (digit : 0 < u) (rank : 0 < r)
    (dimension : max p (max q (max s r)) ≤ 2^c)
    (fits : Q ≤ 2^k) (dim : Cyclic.size (2^u) ≤ 2^k)
    (start : 80 ≤ x) (last : Addr H W (x+8*block u Q+8*(Q*volume p q s r n)))
    (bits : sizeWidth k c n ≤ W) :
    ∃ t l, l ≤ sizeCost k n ∧ Eval H W (sizeCmd u p q s r) m t l ∧
      t 47 = ↑(block u Q) ∧ t 48 = ↑(Q*volume p q s r n : Nat) ∧
      t 29 = n ∧ t 46 = Q ∧ t 49 = x ∧ (∀ j, sizeSafe j → t j = m j) := by
  obtain ⟨room,width⟩ := Nat.max_le.mp bits
  have dn : Data W (n : Int) :=
    Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self n) 2) (by omega)
  obtain ⟨a,l,cost,first,z,o,saved,cap,keep⟩ := beginSize_eval len modulus pos digit fits dim
    (last.down (by omega)) room dn
  have ax := (keep 49 (by decide)).trans base
  have aq := (keep 46 (by decide)).trans modulus
  obtain ⟨t,second,v,h,n',same⟩ :=
    endSize_eval z o ax saved aq cap pos (by omega) dimension start last width
  refine ⟨_,_,?_,first.seq second,v,h,n',(same 46 (by decide)).trans aq,
    (same 49 (by decide)).trans ax,fun j hj => (same j hj).trans (keep j hj)⟩
  unfold sizeCost
  omega

end MSSC.RAM.Flow.RingK
