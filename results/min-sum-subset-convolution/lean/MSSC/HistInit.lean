import MSSC.HistState
import MSSC.SliceInit
import MSSC.FoldPad

/-! Initialize the histogram by recovering the number of words from
the tensor power, and clear one cell for every word and residue. -/
namespace MSSC.RAM.Flow.HistK

variable {p n src cnt dst H W a r y P Q k : Nat} {m : Mem}

private def ready (src cnt : Nat) : Cmd :=
  .seq (.op (.add 21 22 2))
  (.seq (.op (.add 10 20 2))
  (.seq (.op (.mul 11 46 21))
  (.seq (.op (.add 22 src 2))
        (.op (.add 23 cnt 2)))))

def init (p src cnt dst : Nat) : Cmd :=
  .seq (.op (.add 20 dst 2))
  (.seq (.op (.add 21 dst 2))
  (.seq (SliceK.init p p) (.seq (ready src cnt) FoldK.clear)))

def initCost (p n Q : Nat) := 4*n + 5*(Q*p^n) + 14

private theorem ready_eval (hs : 4 ≤ src ∧ src ≤ 9) (hc : 4 ≤ cnt ∧ cnt ≤ 9)
    (z : m 2 = 0) (o : m 3 = 1) (base : m 20 = y) (words : m 22 = P)
    (modulus : m 46 = Q) (ptr : m src = a) (rem : m cnt = r) (posQ : 0 < Q)
    (last : Addr H W (a+3*r)) (far : Addr H W (y+Q*P)) (out : 80 ≤ y) :
    ∃ t, Eval H W (ready src cnt) m t 5 ∧ Head t a y P Q r ∧
      t 10 = y ∧ t 11 = ↑(Q*P : Nat) ∧ (∀ j, j < 10 ∨ 25 < j → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 46) : Addr H W j := far.down (by omega)
  have size := Nat.le_mul_of_pos_left P posQ
  have r₂ := reg 2 (by decide)
  have r₂₁ := reg 21 (by decide)
  have r₂₂ := reg 22 (by decide)
  let b := write m 21 P
  let c := write b 10 y
  let d := write c 11 (Q*P : Nat)
  let e := write d 22 a
  let f := write e 23 r
  have e₁ := Eval.binary .add (m:=m) r₂₁ r₂₂ r₂ (far.down (j:=P) (by omega)).data
    (by simp [Bin.apply,words,z])
  have e₂ := Eval.binary .add (m:=b) (reg 10 (by decide)) (reg 20 (by decide)) r₂
    (far.down (j:=y) (by omega)).data (by simp [Bin.apply,b,write,base,z])
  have e₃ := Eval.binary .mul (m:=c) (reg 11 (by decide)) (reg 46 (by decide)) r₂₁
    (far.down (j:=Q*P) (by omega)).data (by simp [Bin.apply,c,b,write,modulus])
  have e₄ := Eval.binary .add (m:=d) r₂₂ (reg src (by omega)) r₂
    (last.down (j:=a) (by omega)).data
    (by simp [Bin.apply,d,c,b,write,show src ≠ 11 by omega,show src ≠ 10 by omega,
      show src ≠ 21 by omega,ptr,z])
  have e₅ := Eval.binary .add (m:=e) (reg 23 (by decide)) (reg cnt (by omega)) r₂
    (last.down (j:=r) (by omega)).data
    (by simp [Bin.apply,e,d,c,b,write,show cnt ≠ 22 by omega,show cnt ≠ 11 by omega,
      show cnt ≠ 10 by omega,show cnt ≠ 21 by omega,rem,z])
  refine ⟨f,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_,?_,?_⟩
  · constructor <;> simp [f,e,d,c,b,write,z,o,base,modulus]
  · simp [f,e,d,c,write]
  · simp [f,e,d,write]
  · intro j hj
    simp [f,e,d,c,b,write,show j ≠ 23 by omega,show j ≠ 22 by omega,show j ≠ 21 by omega,
      show j ≠ 10 by omega,show j ≠ 11 by omega]

theorem init_eval (hs : 4 ≤ src ∧ src ≤ 9) (hc : 4 ≤ cnt ∧ cnt ≤ 9) (hd : 26 ≤ dst ∧ dst ≤ 28)
    (z : m 2 = 0) (o : m 3 = 1) (len : m 29 = n) (modulus : m 46 = Q)
    (ptr : m src = a) (rem : m cnt = r) (base : m dst = y) (pos : 0 < p) (posQ : 0 < Q)
    (lo : 80 ≤ a) (out : 80 ≤ y) (last : Addr H W (a+3*r)) (far : Addr H W (y+Q*p^n))
    (dim : p ≤ 2^k) (bits : k+n+2 ≤ W) :
    ∃ t, Eval H W (init p src cnt dst) m t (initCost p n Q) ∧ Head t a y (p^n) Q r ∧
      (∀ i, i < Q*p^n → t (y+i) = 0) ∧
      (∀ j, j < 10 ∨ 25 < j → j < y ∨ y+Q*p^n ≤ j → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 28) : Addr H W j := last.down (by omega)
  have room := Nat.le_mul_of_pos_left (p^n) posQ
  have val := (far.down (j:=y) (by omega)).data
  let b := write m 20 y
  let c := write b 21 y
  have e₁ := Eval.binary .add (m:=m) (reg 20 (by decide)) (reg dst hd.2) (reg 2 (by decide))
    val (by simp [Bin.apply,base,z])
  have e₂ := Eval.binary .add (m:=b) (reg 21 (by decide)) (reg dst hd.2) (reg 2 (by decide))
    val (by simp [Bin.apply,b,write,show dst ≠ 20 by omega,base,z])
  obtain ⟨u,run,h,same⟩ := SliceK.init_eval (m:=c) (s:=y) (d:=y) (n:=n)
    (by simp [c,b,write,z]) (by simp [c,b,write,o]) (by simp [c,b,write]) (write_same ..)
    (by simp [c,b,write,len]) pos dim dim (far.down (by omega)) (by omega) bits
  have keep (j : Nat) (hj : j < 10 ∨ 25 < j) : u j = m j := by
    rw [same j (by omega)]
    simp [c,b,write,show j ≠ 21 by omega,show j ≠ 20 by omega]
  obtain ⟨v,prep,head,y',size,save⟩ := ready_eval hs hc h.zero h.one h.src h.count
    ((keep 46 (by decide)).trans modulus) ((keep src (by omega)).trans ptr)
    ((keep cnt (by omega)).trans rem) posQ last far out
  obtain ⟨t,clear,fill,frame⟩ := FoldK.clear_eval head.zero head.one y' size (by omega) far
  have fixed (j : Nat) (hj : j < 10 ∨ 19 < j) (low : j < 80) : t j = v j :=
    frame j (by omega) (by omega) (by omega)
  rw [initCost,show 4*n + 5*(Q*p^n) + 14 = 1+(1+(4*n+6+(5+(5*(Q*p^n)+1)))) by omega]
  refine ⟨_,e₁.seq (e₂.seq (run.seq (prep.seq clear))),?_,fill,?_⟩
  · exact ⟨(fixed 2 (by decide) (by decide)).trans head.zero,
      (fixed 3 (by decide) (by decide)).trans head.one,
      (fixed 20 (by decide) (by decide)).trans head.base,
      (fixed 21 (by decide) (by decide)).trans head.stride,
      (fixed 22 (by decide) (by decide)).trans head.ptr,
      (fixed 23 (by decide) (by decide)).trans head.rem,
      (fixed 46 (by decide) (by decide)).trans head.modulus⟩
  · intro j hj away
    exact (frame _ (by omega) (by omega) away).trans ((save j hj).trans (keep j hj))

end MSSC.RAM.Flow.HistK
