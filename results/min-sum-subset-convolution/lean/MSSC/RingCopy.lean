import MSSC.FlowStep

/-! Read a contiguous row into one column of a second array.
The frame includes the other columns and the input. -/
namespace MSSC.RAM.Flow.RingK

private def copyStep : Cmd :=
  .seq (.op (.load 16 10))
  (.seq (.op (.store 11 16))
  (.seq (.op (.add 10 10 14))
  (.seq (.op (.add 11 11 12))
        (.op (.sub 15 15 14)))))

def copy : Cmd :=
  .seq (.op (.literal 13 0))
  (.seq (.op (.literal 14 1))
  (.seq (.op (.add 15 46 13)) (.loop 15 13 copyStep)))

private theorem copyStep_eval {src dst stride Q H W : Nat} {m : Mem} {x : Int}
    (base : m 10 = src) (out : m 11 = dst) (step : m 12 = stride)
    (zero : m 13 = 0) (one : m 14 = 1) (left : m 15 = ↑(Q+1 : Nat))
    (lo : 64 ≤ src) (hi : 64 ≤ dst)
    (last : Addr H W (src+1)) (far : Addr H W (dst+stride))
    (cnt : Addr H W Q) (input : m src = x) (fit : Data W x) :
    ∃ t, Eval H W copyStep m t 5 ∧
      t 10 = ↑(src+1 : Nat) ∧ t 11 = ↑(dst+stride : Nat) ∧ t 12 = stride ∧
      t 13 = 0 ∧ t 14 = 1 ∧ t 15 = Q ∧ t dst = x ∧
      (∀ j, j < 10 ∨ 19 < j → j ≠ dst → t j = m j) := by
  have reg (i : Nat) (small : i < 64) : Addr H W i := last.down (by omega)
  let a := write m 16 x
  let b := write a dst x
  let c := write b 10 (src+1 : Nat)
  let d := write c 11 (dst+stride : Nat)
  let e := write d 15 Q
  have h₁ := Eval.load (reg 16 (by decide)) (reg 10 (by decide))
    (last.down (by omega)) fit base input
  have h₂ := Eval.store (m:=a) (reg 11 (by decide)) (reg 16 (by decide))
    (far.down (j:=dst) (by omega)) fit (by simp [a, write, out]) (write_same ..)
  have h₃ := Eval.binary .add (m:=b) (reg 10 (by decide)) (reg 10 (by decide))
    (reg 14 (by decide)) last.data
    (by simp [Bin.apply,b,a,write,show 10 ≠ dst by omega,show 14 ≠ dst by omega,base,one])
  have h₄ := Eval.binary .add (m:=c) (reg 11 (by decide)) (reg 11 (by decide))
    (reg 12 (by decide)) far.data
    (by simp [Bin.apply,c,b,a,write,show 11 ≠ dst by omega,show 12 ≠ dst by omega,out,step])
  have h₅ := Eval.binary .sub (m:=d) (reg 15 (by decide)) (reg 15 (by decide))
    (reg 14 (by decide)) cnt.data
    (by simp [Bin.apply,d,c,b,a,write,show 15 ≠ dst by omega,show 14 ≠ dst by omega,left,one])
  refine ⟨e,h₁.seq (h₂.seq (h₃.seq (h₄.seq h₅))),?_,?_,?_,?_,?_,write_same ..,?_,?_⟩
  · simp [e,d,c,write]
  · simp [e,d,write]
  · simp [e,d,c,b,a,write,show 12 ≠ dst by omega,step]
  · simp [e,d,c,b,a,write,show 13 ≠ dst by omega,zero]
  · simp [e,d,c,b,a,write,show 14 ≠ dst by omega,one]
  · simp [e,d,c,b,write,show dst ≠ 15 by omega,show dst ≠ 11 by omega,show dst ≠ 10 by omega]
  · intro j hj ne
    simp [e,d,c,b,a,write,ne,show j ≠ 15 by omega,show j ≠ 11 by omega,show j ≠ 10 by omega,
      show j ≠ 16 by omega]

private theorem copyLoop_eval {src dst stride Q H W : Nat} {m : Mem} {f : Fin Q → Int}
    (base : m 10 = src) (out : m 11 = dst) (step : m 12 = stride)
    (zero : m 13 = 0) (one : m 14 = 1) (left : m 15 = Q)
    (lo : 64 ≤ src) (hi : 64 ≤ dst)
    (last : Addr H W (src+Q)) (far : Addr H W (dst+Q*stride))
    (sep : src+Q ≤ dst ∨ dst+Q*stride ≤ src) (pos : 0 < stride)
    (input : ∀ i : Fin Q, m (src+i.val) = f i) (fit : ∀ i : Fin Q, Data W (f i)) :
    ∃ t, Eval H W (.loop 15 13 copyStep) m t (7*Q+1) ∧
      (∀ i : Fin Q, t (dst+i.val*stride) = f i) ∧
      (∀ j, j < 10 ∨ 19 < j → (∀ i : Fin Q, j ≠ dst+i.val*stride) → t j = m j) := by
  induction Q generalizing src dst m with
  | zero =>
    exact ⟨m, .done (last.down (by omega)) (by omega), fun i => Fin.elim0 i, fun _ _ _ => rfl⟩
  | succ Q ih =>
    rw [Nat.succ_mul] at far sep
    obtain ⟨v,run,s',d',l',z',o',n',first,keep⟩ := copyStep_eval base out step zero one left
      lo hi (last.down (by omega)) (far.down (by omega)) (last.down (by omega)) (input 0) (fit 0)
    have next (i : Fin Q) : v (src+1+i.val) = f i.succ := by
      have old := input i.succ
      rw [Fin.val_succ] at old
      rw [keep _ (by omega) (by omega),show src+1+i.val = src+(i.val+1) by omega]
      exact old
    obtain ⟨t,tail,values,frame⟩ := ih s' d' l' z' o' n' (by omega) (by omega)
      (last.down (by omega)) (far.down (by omega)) (by omega) next (fun i => fit i.succ)
    rw [show 7*(Q+1)+1 = 1+5+1+(7*Q+1) by omega]
    refine ⟨t, .again (last.down (by omega)) (by omega) run (last.down (by omega))
      (Int.le_of_eq z') tail, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.val_zero, Nat.zero_mul, Nat.add_zero]
        exact (frame dst (by omega) (by intro i; omega)).trans first
      | succ i =>
        rw [Fin.val_succ, Nat.succ_mul, show dst+(i.val*stride+stride) =
          dst+stride+i.val*stride by omega]
        exact values i
    · intro j safe away
      apply Eq.trans (frame j safe ?_) (keep j safe ?_)
      · intro i
        have h := away i.succ
        rw [Fin.val_succ, Nat.succ_mul] at h
        omega
      · simpa using away 0

theorem copy_eval {src dst stride Q H W : Nat} {m : Mem} {f : Fin Q → Int}
    (base : m 10 = src) (out : m 11 = dst) (step : m 12 = stride) (len : m 46 = Q)
    (lo : 64 ≤ src) (hi : 64 ≤ dst)
    (last : Addr H W (src+Q)) (far : Addr H W (dst+Q*stride))
    (sep : src+Q ≤ dst ∨ dst+Q*stride ≤ src) (pos : 0 < stride)
    (input : ∀ i : Fin Q, m (src+i.val) = f i) (fit : ∀ i : Fin Q, Data W (f i)) :
    ∃ t, Eval H W copy m t (7*Q+4) ∧
      (∀ i : Fin Q, t (dst+i.val*stride) = f i) ∧
      (∀ j, j < 10 ∨ 19 < j → (∀ i : Fin Q, j ≠ dst+i.val*stride) → t j = m j) := by
  have reg (i : Nat) (small : i < 64) : Addr H W i := last.down (by omega)
  have cnt : Addr H W Q := last.down (by omega)
  let a := write m 13 0
  let b := write a 14 1
  let c := write b 15 Q
  have e₁ : Eval H W (.op (.literal 13 0)) m a 1 :=
    .op (.literal (reg 13 (by decide)) (reg 0 (by decide)).data)
  have e₂ : Eval H W (.op (.literal 14 1)) a b 1 :=
    .op (.literal (reg 14 (by decide)) (reg 1 (by decide)).data)
  have e₃ := Eval.binary .add (m:=b) (reg 15 (by decide)) (reg 46 (by decide))
    (reg 13 (by decide)) cnt.data (by simp [Bin.apply, b, a, write, len])
  have same (j : Nat) (safe : j < 13 ∨ 15 < j) : c j = m j := by
    simp [c, b, a, write, show j ≠ 13 by omega, show j ≠ 14 by omega, show j ≠ 15 by omega]
  obtain ⟨t, run, values, keep⟩ := copyLoop_eval (m:=c)
    ((same 10 (by decide)).trans base) ((same 11 (by decide)).trans out)
    ((same 12 (by decide)).trans step) (by simp [c, b, a, write]) (by simp [c, b, write])
    (write_same ..) lo hi last far sep pos (fun i => (same _ (by omega)).trans (input i)) fit
  rw [show 7*Q+4 = 1+(1+(1+(7*Q+1))) by omega]
  exact ⟨t, e₁.seq (e₂.seq (e₃.seq run)), values,
    fun j safe away => (keep j safe away).trans (same j (by omega))⟩

end MSSC.RAM.Flow.RingK
