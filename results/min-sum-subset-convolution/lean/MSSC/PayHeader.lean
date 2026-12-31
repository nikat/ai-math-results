import MSSC.ChoosePair

/-! Load the eight words immediately preceding the report tape and
recover the radix from the two consecutive axis base addresses. -/
namespace MSSC.RAM.Flow.PayK

variable {H W q a M u L w r G F N : Nat} {m t : Mem}

structure Header (m : Mem) (q a M u L w r G F : Nat) : Prop where
  start : m (q-1) = a
  length : m (q-2) = M
  out : m (q-3) = u
  size : m (q-4) = L
  digits : m (q-5) = w
  labels : m (q-6) = r
  dense : m (q-7) = G
  field : m (q-8) = F

theorem Header.transfer (src : Header m q a M u L w r G F) (lo : 8 ≤ q)
    (same : ∀ j, q-8 ≤ j → j < q → t j = m j) : Header t q a M u L w r G F :=
  ⟨(same _ (by omega) (by omega)).trans src.start,
   (same _ (by omega) (by omega)).trans src.length,
   (same _ (by omega) (by omega)).trans src.out,
   (same _ (by omega) (by omega)).trans src.size,
   (same _ (by omega) (by omega)).trans src.digits,
   (same _ (by omega) (by omega)).trans src.labels,
   (same _ (by omega) (by omega)).trans src.dense,
   (same _ (by omega) (by omega)).trans src.field⟩

private def grab (s j : Nat) : Cmd := .seq (.op (.sub 11 s 3)) (.op (.load j 11))

private theorem grab_eval {s j p z : Nat} (one : m 3 = 1) (ptr : m s = ↑(p+1 : Nat))
    (cell : m p = z) (data : Data W (z : Int)) (hs : s ≤ 38) (hj : 24 ≤ j ∧ j ≤ 37)
    (low : 80 ≤ p) (last : Addr H W p) :
    ∃ t, Eval H W (grab s j) m t 2 ∧ t 11 = p ∧ t j = z ∧
      (∀ i, i ≠ 11 → i ≠ j → t i = m i) := by
  have cur := last.down (j:=11) (by omega)
  have e₁ := Eval.binary .sub (m:=m) cur (last.down (j:=s) (by omega))
    (last.down (j:=3) (by omega)) last.data (by simp [Bin.apply,ptr,one])
  have e₂ := Eval.load (m:=write m 11 p) (last.down (j:=j) (by omega)) cur last data
    (write_same ..) (by simp [write,show p ≠ 11 by omega,cell])
  refine ⟨_,e₁.seq e₂,?_,write_same ..,?_⟩
  · simp [write,show 11 ≠ j by omega]
  · intro i h₁ h₂
    simp [write,h₁,h₂]

def header : Cmd :=
  .seq (grab 38 24)
  (.seq (grab 11 25)
  (.seq (grab 11 27)
  (.seq (grab 11 30)
  (.seq (grab 11 31)
  (.seq (grab 11 34)
  (.seq (grab 11 35)
  (.seq (grab 11 37)
  (.seq (.op (.add 33 24 2))
  (.seq (.op (.sub 28 41 40))
        (.op (.literal 10 2)))))))))))

theorem header_eval (ptr : m 38 = q) (zero : m 2 = 0) (one : m 3 = 1)
    (x : m 40 = ↑(132*N : Nat)) (y : m 41 = ↑(133*N : Nat))
    (src : Header m q a M u L w r G F) (lo : 100 ≤ q) (last : Addr H W q)
    (da : Data W (a : Int)) (dm : Data W (M : Int)) (du : Data W (u : Int))
    (dl : Data W (L : Int)) (dw : Data W (w : Int)) (dr : Data W (r : Int))
    (dg : Data W (G : Int)) (df : Data W (F : Int)) (dn : Data W (N : Int)) :
    ∃ t, Eval H W header m t 19 ∧ t 24 = a ∧ t 25 = M ∧ t 27 = u ∧ t 30 = L ∧
      t 31 = w ∧ t 34 = r ∧ t 35 = G ∧ t 37 = F ∧ t 33 = a ∧ t 28 = N ∧ t 10 = 2 ∧
      (∀ j, QuotaK.retained j ∨ j = 2 ∨ j = 3 ∨ j = 38 ∨ j = 39 → t j = m j) := by
  obtain ⟨t1,e1,p1,h1,f1⟩ := grab_eval (j:=24) (p:=q-1) one
    (by rw [ptr,show q-1+1 = q by omega]) src.start
    da (by decide) (by decide) (by omega) (last.down (by omega))
  have s1 (j : Nat) (hj : j < 10 ∨ 37 < j) :=
    f1 j (by omega) (by omega)
  obtain ⟨t2,e2,p2,h2,f2⟩ := grab_eval (j:=25) (p:=q-2) ((s1 _ (by decide)).trans one)
    (by rw [p1,show q-2+1 = q-1 by omega]) ((s1 _ (by omega)).trans src.length)
    dm (by decide) (by decide) (by omega) (last.down (by omega))
  have s2 (j : Nat) (hj : j < 10 ∨ 37 < j) :=
    (f2 j (by omega) (by omega)).trans (s1 _ hj)
  obtain ⟨t3,e3,p3,h3,f3⟩ := grab_eval (j:=27) (p:=q-3) ((s2 _ (by decide)).trans one)
    (by rw [p2,show q-3+1 = q-2 by omega]) ((s2 _ (by omega)).trans src.out)
    du (by decide) (by decide) (by omega) (last.down (by omega))
  have s3 (j : Nat) (hj : j < 10 ∨ 37 < j) :=
    (f3 j (by omega) (by omega)).trans (s2 _ hj)
  obtain ⟨t4,e4,p4,h4,f4⟩ := grab_eval (j:=30) (p:=q-4) ((s3 _ (by decide)).trans one)
    (by rw [p3,show q-4+1 = q-3 by omega]) ((s3 _ (by omega)).trans src.size)
    dl (by decide) (by decide) (by omega) (last.down (by omega))
  have s4 (j : Nat) (hj : j < 10 ∨ 37 < j) :=
    (f4 j (by omega) (by omega)).trans (s3 _ hj)
  obtain ⟨t5,e5,p5,h5,f5⟩ := grab_eval (j:=31) (p:=q-5) ((s4 _ (by decide)).trans one)
    (by rw [p4,show q-5+1 = q-4 by omega]) ((s4 _ (by omega)).trans src.digits)
    dw (by decide) (by decide) (by omega) (last.down (by omega))
  have s5 (j : Nat) (hj : j < 10 ∨ 37 < j) :=
    (f5 j (by omega) (by omega)).trans (s4 _ hj)
  obtain ⟨t6,e6,p6,h6,f6⟩ := grab_eval (j:=34) (p:=q-6) ((s5 _ (by decide)).trans one)
    (by rw [p5,show q-6+1 = q-5 by omega]) ((s5 _ (by omega)).trans src.labels)
    dr (by decide) (by decide) (by omega) (last.down (by omega))
  have s6 (j : Nat) (hj : j < 10 ∨ 37 < j) :=
    (f6 j (by omega) (by omega)).trans (s5 _ hj)
  obtain ⟨t7,e7,p7,h7,f7⟩ := grab_eval (j:=35) (p:=q-7) ((s6 _ (by decide)).trans one)
    (by rw [p6,show q-7+1 = q-6 by omega]) ((s6 _ (by omega)).trans src.dense)
    dg (by decide) (by decide) (by omega) (last.down (by omega))
  have s7 (j : Nat) (hj : j < 10 ∨ 37 < j) :=
    (f7 j (by omega) (by omega)).trans (s6 _ hj)
  obtain ⟨t8,e8,_,h8,f8⟩ := grab_eval (j:=37) (p:=q-8) ((s7 _ (by decide)).trans one)
    (by rw [p7,show q-8+1 = q-7 by omega]) ((s7 _ (by omega)).trans src.field)
    df (by decide) (by decide) (by omega) (last.down (by omega))
  have s8 (j : Nat) (hj : j < 10 ∨ 37 < j) :=
    (f8 j (by omega) (by omega)).trans (s7 _ hj)
  have start : t8 24 = a := by
    rw [f8 _ (by decide) (by decide),f7 _ (by decide) (by decide),f6 _ (by decide) (by decide),
      f5 _ (by decide) (by decide),f4 _ (by decide) (by decide),f3 _ (by decide) (by decide),
      f2 _ (by decide) (by decide),h1]
  have reg (j : Nat) (hj : j ≤ 41) : Addr H W j := last.down (by omega)
  let t9 := write t8 33 a
  let t10 := write t9 28 N
  have e9 := Eval.binary .add (m:=t8) (reg 33 (by decide)) (reg 24 (by decide))
    (reg 2 (by decide)) da (by simp [Bin.apply,start,(s8 2 (by decide)).trans zero])
  have e10 := Eval.binary .sub (m:=t9) (reg 28 (by decide)) (reg 41 (by decide))
    (reg 40 (by decide)) dn (by
      simp [Bin.apply,t9,write,(s8 40 (by decide)).trans x,(s8 41 (by decide)).trans y]
      omega)
  have e11 : Eval H W (.op (.literal 10 2)) t10 (write t10 10 2) 1 :=
    .op (.literal (reg 10 (by decide)) (reg 2 (by decide)).data)
  have save (j : Nat) (hj : j ≠ 10 ∧ j ≠ 28 ∧ j ≠ 33) :
      write t10 10 2 j = t8 j := by
    simp [t10,t9,write,hj.1,hj.2.1,hj.2.2]
  refine ⟨_,e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq
    (e9.seq (e10.seq e11))))))))),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,write_same ..,?_⟩
  · exact (save _ (by decide)).trans start
  · rw [save _ (by decide),f8 _ (by decide) (by decide),f7 _ (by decide) (by decide),
      f6 _ (by decide) (by decide),f5 _ (by decide) (by decide),
      f4 _ (by decide) (by decide),f3 _ (by decide) (by decide),
      h2]
  · rw [save _ (by decide),f8 _ (by decide) (by decide),f7 _ (by decide) (by decide),
      f6 _ (by decide) (by decide),f5 _ (by decide) (by decide),
      f4 _ (by decide) (by decide),h3]
  · rw [save _ (by decide),f8 _ (by decide) (by decide),f7 _ (by decide) (by decide),
      f6 _ (by decide) (by decide),f5 _ (by decide) (by decide),
      h4]
  · rw [save _ (by decide),f8 _ (by decide) (by decide),f7 _ (by decide) (by decide),
      f6 _ (by decide) (by decide),h5]
  · rw [save _ (by decide),f8 _ (by decide) (by decide),f7 _ (by decide) (by decide),
      h6]
  · rw [save _ (by decide),f8 _ (by decide) (by decide),h7]
  · rw [save _ (by decide),h8]
  · simp [t10,t9,write]
  · simp [t10,write]
  · intro j hj
    unfold QuotaK.retained at hj
    rw [save _ (by omega),f8 _ (by omega) (by omega),f7 _ (by omega) (by omega),
      f6 _ (by omega) (by omega),f5 _ (by omega) (by omega),f4 _ (by omega) (by omega),
      f3 _ (by omega) (by omega),f2 _ (by omega) (by omega),f1 _ (by omega) (by omega)]

end MSSC.RAM.Flow.PayK
