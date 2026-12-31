import MSSC.SliceSweep

/-! One iteration on the two buffers. The running length is always
divisible by the input alphabet size before the sweep. -/
namespace MSSC.RAM.Flow.SliceK

variable {p q s d L H W k w i r : Nat} {m t v : Mem}
  {M : Kron.Matrix p q} {f : Nat → Int}

variable {n : Nat}

structure Head (s d N n p q : Nat) (m : Mem) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  src : m 20 = s
  dst : m 21 = d
  count : m 22 = N
  left : m 23 = n
  cols : m 24 = p
  rows : m 25 = q

def start : Cmd := .seq (.op (.add 10 20 2))
  (.seq (.op (.add 11 21 2)) (.op (.div 12 22 24)))

def switch : Cmd := .seq (.op (.mul 22 25 12))
  (.seq (.op (.add 10 20 2))
  (.seq (.op (.add 20 21 2))
  (.seq (.op (.add 21 10 2)) (.op (.sub 23 23 3)))))

def rotate (M : Kron.Matrix p q) : Cmd := .seq start (.seq (sweep p (rows M)) switch)

theorem Head.frame {N : Nat} (h : Head s d N n p q m)
    (same : ∀ j, j < 10 ∨ 19 < j → j < 64 → t j = m j) : Head s d N n p q t :=
  ⟨(same 2 (by decide) (by decide)).trans h.zero,
   (same 3 (by decide) (by decide)).trans h.one,
   (same 20 (by decide) (by decide)).trans h.src,
   (same 21 (by decide) (by decide)).trans h.dst,
   (same 22 (by decide) (by decide)).trans h.count,
   (same 23 (by decide) (by decide)).trans h.left,
   (same 24 (by decide) (by decide)).trans h.cols,
   (same 25 (by decide) (by decide)).trans h.rows⟩

private theorem start_eval (free : Room H W s d L p q) (hp : 0 < p)
    (head : Head s d (p*L) n p q m) :
    ∃ t, Eval H W start m t 3 ∧ t 10 = s ∧ t 11 = d ∧ t 12 = L ∧
      (∀ j, j < 10 ∨ 12 < j → t j = m j) := by
  have reg := free.last.down (j:=25) (by have := free.src; omega)
  have h := free.far
  rw [Nat.succ_mul] at h
  have e1 := Eval.binary .add (m:=m) (reg.down (j:=10) (by decide))
    (reg.down (j:=20) (by decide)) (reg.down (j:=2) (by decide)) (free.last.down (j:=s) (by omega)).data
    (by simp [Bin.apply,head.src,head.zero])
  let x1 := write m 10 (s : Nat)
  have e2 := Eval.binary .add (m:=x1) (reg.down (j:=11) (by decide))
    (reg.down (j:=21) (by decide)) (reg.down (j:=2) (by decide)) (h.down (j:=d) (by omega)).data
    (by simp [Bin.apply,x1,write,head.dst,head.zero])
  let x2 := write x1 11 (d : Nat)
  have e3 := Eval.binary .div (m:=x2) (reg.down (j:=12) (by decide))
    (reg.down (j:=22) (by decide)) (reg.down (j:=24) (by decide)) (h.down (j:=L) (by omega)).data
    (by simp [Bin.apply,x2,x1,write,head.count,head.cols,Int.mul_ediv_cancel_left _ (show (p:Int) ≠ 0 by omega)])
  let x3 := write x2 12 (L : Nat)
  refine ⟨x3,e1.seq (e2.seq e3),by simp [x3,x2,x1,write],by simp [x3,x2,write],write_same ..,?_⟩
  intro j hj
  simp [x3,x2,x1,write,show j ≠ 10 by omega,show j ≠ 11 by omega,show j ≠ 12 by omega]

private theorem switch_eval (free : Room H W s d L p q)
    (head : Head s d (p*L) (n+1) p q m) (stride : m 12 = L) (height : n+2 ≤ W) :
    ∃ t, Eval H W switch m t 5 ∧ Head d s (q*L) n p q t ∧
      (∀ j, j < 10 ∨ 25 < j → t j = m j) := by
  have reg := free.last.down (j:=25) (by have := free.src; omega)
  have h := free.far
  rw [Nat.succ_mul] at h
  have dn : Data W (n : Int) := Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self _) _) height
  have e1 := Eval.binary .mul (m:=m) (reg.down (j:=22) (by decide))
    reg (reg.down (j:=12) (by decide)) (h.down (j:=q*L) (by omega)).data
    (by simp [Bin.apply,head.rows,stride])
  let x1 := write m 22 (q*L : Nat)
  have e2 := Eval.binary .add (m:=x1) (reg.down (j:=10) (by decide))
    (reg.down (j:=20) (by decide)) (reg.down (j:=2) (by decide)) (free.last.down (j:=s) (by omega)).data
    (by simp [Bin.apply,x1,write,head.src,head.zero])
  let x2 := write x1 10 (s : Nat)
  have e3 := Eval.binary .add (m:=x2) (reg.down (j:=20) (by decide))
    (reg.down (j:=21) (by decide)) (reg.down (j:=2) (by decide)) (h.down (j:=d) (by omega)).data
    (by simp [Bin.apply,x2,x1,write,head.dst,head.zero])
  let x3 := write x2 20 (d : Nat)
  have e4 := Eval.binary .add (m:=x3) (reg.down (j:=21) (by decide))
    (reg.down (j:=10) (by decide)) (reg.down (j:=2) (by decide)) (free.last.down (j:=s) (by omega)).data
    (by simp [Bin.apply,x3,x2,x1,write,head.zero])
  let x4 := write x3 21 (s : Nat)
  have e5 := Eval.binary .sub (m:=x4) (reg.down (j:=23) (by decide))
    (reg.down (j:=23) (by decide)) (reg.down (j:=3) (by decide)) dn
    (by simp [Bin.apply,x4,x3,x2,x1,write,head.left,head.one])
  let x5 := write x4 23 (n : Nat)
  refine ⟨x5,e1.seq (e2.seq (e3.seq (e4.seq e5))),?_,?_⟩
  · constructor <;> simp [x5,x4,x3,x2,x1,write,head.zero,head.one,head.rows,head.cols]
  · intro j hj
    simp [x5,x4,x3,x2,x1,write,show j ≠ 10 by omega,show j ≠ 20 by omega,show j ≠ 21 by omega,
      show j ≠ 22 by omega,show j ≠ 23 by omega]


theorem rotate_eval (free : Room H W s d L p q)
    (pos : 0 < p) (hp : p ≤ 2^k) (hc : ∀ b a, (M b a).natAbs ≤ 2^k)
    (hv : ∀ j, j < p*L → (f j).natAbs ≤ 2^w) (bits : 2*k+w+2 ≤ W)
    (src : Tape s (p*L) f m) (head : Head s d (p*L) (n+1) p q m)
    (height : n+2 ≤ W) :
    ∃ t, Eval H W (rotate M) m t (L*(q*(6*p+3)+6)+11) ∧
      Head d s (q*L) n p q t ∧ Tape d (q*L) (Kron.rotateSlice M L f) t ∧
      (∀ j, j < 10 ∨ 25 < j → j < d ∨ d+q*L ≤ j → t j = m j) := by
  obtain ⟨x,init,base,dst,size,fr⟩ := start_eval free pos head
  have sx : Tape s (p*L) f x :=
    fun j hj => (fr _ (by have := free.src; omega)).trans (src j hj)
  have hx := head.frame (t:=x) (fun j hj _ => fr _ (by omega))
  obtain ⟨u,run,out,same⟩ := sweep_eval free hp hc hv bits sx hx.zero hx.one base dst size
  have hu := hx.frame (t:=u) (fun j hj lo => same j (by omega) (by have := free.dst; omega))
  have stride := (same 12 (by decide) (by have := free.dst; omega)).trans size
  obtain ⟨t,back,ht,keep⟩ := switch_eval free hu stride height
  rw [show L*(q*(6*p+3)+6)+11 = 3+(sweepCost p q L+5) by unfold sweepCost; omega]
  refine ⟨_,init.seq (run.seq back),ht,?_,?_⟩
  · intro j hj
    exact (keep _ (by have := free.dst; omega)).trans (out j hj)
  · intro j hj outside
    exact (keep j hj).trans ((same j (by omega) outside).trans (fr j (by omega)))

end MSSC.RAM.Flow.SliceK
