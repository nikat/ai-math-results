import MSSC.EmitStack
import MSSC.OrderTally

/-! On a strictly larger key, discard the preceding positive run by
resetting its two cursors. The stack contents need no clearing. -/
namespace MSSC.RAM.Flow.OrderK

variable {m : Mem} {prevKey key b H W w : Nat} {ps : List Int}

private def emptyRun : Cmd :=
  .seq (.op (.add 25 33 2)) (.op (.literal 26 0))

private theorem emptyRun_eval (z : m 2 = 0) (base : m 33 = b)
    (lo : 80 ≤ b) (addr : Addr H W b) :
    ∃ t, Eval H W emptyRun m t 2 ∧ t 25 = b ∧ t 26 = 0 ∧
      (∀ j, j ≠ 25 → j ≠ 26 → t j = m j) := by
  let a := write m 25 b
  have e₁ := Eval.binary .add (m:=m) (addr.down (j:=25) (by omega))
    (addr.down (j:=33) (by omega)) (addr.down (j:=2) (by omega)) addr.data
    (by simp [Bin.apply,base,z])
  have e₂ : Eval H W (.op (.literal 26 0)) a (write a 26 0) 1 :=
    .op (.literal (addr.down (by omega)) (addr.down (j:=0) (by omega)).data)
  refine ⟨_,e₁.seq e₂,by simp [a,write],write_same ..,?_⟩
  intro j hj hk
  simp [a,write,hj,hk]

def beginEmit : Cmd := .seq (.op (.literal 24 0)) emptyRun

theorem beginEmit_eval (z : m 2 = 0) (base : m 33 = b)
    (addr : Addr H W b) (lo : 80 ≤ b) :
    ∃ t, Eval H W beginEmit m t 3 ∧ t 24 = 0 ∧ t 25 = b ∧ t 26 = 0 ∧
      (∀ j, j ≠ 24 → j ≠ 25 → j ≠ 26 → t j = m j) := by
  let a := write m 24 0
  have e : Eval H W (.op (.literal 24 0)) m a 1 :=
    .op (.literal (addr.down (by omega)) (addr.down (j:=0) (by omega)).data)
  obtain ⟨t,run,ptr,len,save⟩ := emptyRun_eval (m:=a) (by simp [a,write,z])
    (by simp [a,write,base]) lo addr
  exact ⟨_,e.seq run,(save 24 (by decide) (by decide)).trans (write_same ..),ptr,len,
    fun j hj hk hl => (save j hk hl).trans (write_other hj _ _)⟩

def reset : Cmd :=
  .seq (.op (.sub 15 13 24))
  (.seq (.op (.add 24 13 2))
    (.branch 15 2 emptyRun .skip))

theorem reset_eval (prev : m 24 = prevKey) (ptr : m 25 = ↑(b+ps.length : Nat))
    (len : m 26 = ps.length) (base : m 33 = b) (now : m 13 = key) (z : m 2 = 0)
    (order : prevKey ≤ key) (lo : 80 ≤ b) (addr : Addr H W b)
    (bound : key ≤ 2^w) (bits : w+4 ≤ W) :
    ∃ t l, l ≤ 6 ∧ Eval H W reset m t l ∧ t 24 = key ∧
      t 25 = ↑(b+(if key = prevKey then ps else []).length : Nat) ∧
      t 26 = ↑(if key = prevKey then ps else []).length ∧
      (∀ j, j ≠ 15 → j ≠ 24 → j ≠ 25 → j ≠ 26 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 33) : Addr H W j := addr.down (by omega)
  have small (x : Nat) (h : x ≤ 2^w) : Data W (x : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=w) (by simpa using h)) (by omega)
  have r₂ := reg 2 (by decide)
  have r₁₃ := reg 13 (by decide)
  have r₁₅ := reg 15 (by decide)
  have r₂₄ := reg 24 (by decide)
  let a := write m 15 (key-prevKey : Nat)
  let c := write a 24 key
  have e₁ := Eval.binary .sub (m:=m) r₁₅ r₁₃ r₂₄ (small (key-prevKey) (by omega))
    (by rw [Bin.apply,now,prev,Int.natCast_sub order])
  have e₂ := Eval.binary .add (m:=a) r₂₄ r₁₃ r₂ (small key bound)
    (by simp [Bin.apply,a,write,now,z])
  have diff : c 15 = ↑(key-prevKey : Nat) := by simp [c,a,write]
  have save (j : Nat) (hj : j ≠ 15) (hk : j ≠ 24) : c j = m j := by simp [c,a,write,hj,hk]
  by_cases eq : key = prevKey
  · have off : c 15 ≤ 0 := by omega
    refine ⟨c,_,?_,e₁.seq (e₂.seq (.elseNonpos r₁₅ off (.skip _))),
      write_same ..,?_,?_,fun j hj hk _ _ => save j hj hk⟩
    · decide
    · simp [c,a,write,ptr,eq]
    · simp [c,a,write,len,eq]
  · obtain ⟨t,clear,newPtr,newLen,keep⟩ := emptyRun_eval
      ((save 2 (by decide) (by decide)).trans z)
      ((save 33 (by decide) (by decide)).trans base) lo addr
    have ret : t 2 ≤ 0 := Int.le_of_eq ((keep 2 (by decide) (by decide)).trans
      ((save 2 (by decide) (by decide)).trans z))
    have on : 0 < c 15 := by omega
    refine ⟨t,_,?_,e₁.seq (e₂.seq (.thenPos r₁₅ on clear r₂ ret)),
      (keep 24 (by decide) (by decide)).trans (write_same ..),?_,?_,?_⟩
    · decide
    · simpa [eq] using newPtr
    · simpa [eq] using newLen
    · exact fun j hj hk hl hm => (keep j hl hm).trans (save j hj hk)

end MSSC.RAM.Flow.OrderK
