import MSSC.RingCopy

/-! Register-selected contiguous reads and strided writes. -/
namespace MSSC.RAM.Flow.RingK

def transfer (s d l : Nat) : Cmd :=
  .seq (.op (.literal 13 0))
  (.seq (.op (.add 10 s 13))
  (.seq (.op (.add 11 d 13))
  (.seq (.op (.add 12 l 13)) copy)))

theorem transfer_eval {s d l a b N H W Q : Nat} {m : Mem} {f : Fin Q → Int}
    (regs : Addr H W 79) (hs : 64 ≤ s ∧ s ≤ 79) (hd : 64 ≤ d ∧ d ≤ 79)
    (hl : 64 ≤ l ∧ l ≤ 79)
    (base : m s = a) (out : m d = b) (step : m l = N) (len : m 46 = Q)
    (lo : 80 ≤ a) (hi : 80 ≤ b) (last : Addr H W (a+Q)) (far : Addr H W (b+Q*N))
    (sep : a+Q ≤ b ∨ b+Q*N ≤ a) (pos : 0 < N) (size : Addr H W N)
    (input : ∀ i : Fin Q, m (a+i.val) = f i) (fit : ∀ i : Fin Q, Data W (f i)) :
    ∃ t, Eval H W (transfer s d l) m t (7*Q+8) ∧
      (∀ i : Fin Q, t (b+i.val*N) = f i) ∧
      (∀ j, j < 10 ∨ 19 < j → (∀ i : Fin Q, j ≠ b+i.val*N) → t j = m j) := by
  let m₁ := write m 13 0
  let m₂ := write m₁ 10 a
  let m₃ := write m₂ 11 b
  let m₄ := write m₃ 12 N
  have small (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  have e₁ : Eval H W (.op (.literal 13 0)) m m₁ 1 :=
    .op (.literal (small _ (by decide)) (small 0 (by decide)).data)
  have e₂ := Eval.binary .add (m:=m₁) (small 10 (by decide))
    (small s hs.2) (small 13 (by decide)) (last.down (j:=a) (by omega)).data
    (by simp [Bin.apply,m₁,write,show s ≠ 13 by omega,base])
  have e₃ := Eval.binary .add (m:=m₂) (small 11 (by decide))
    (small d hd.2) (small 13 (by decide)) (far.down (j:=b) (by omega)).data
    (by simp [Bin.apply,m₂,m₁,write,show d ≠ 10 by omega,show d ≠ 13 by omega,out])
  have e₄ := Eval.binary .add (m:=m₃) (small 12 (by decide))
    (small l hl.2) (small 13 (by decide)) size.data
    (by simp [Bin.apply,m₃,m₂,m₁,write,show l ≠ 11 by omega,show l ≠ 10 by omega,
      show l ≠ 13 by omega,step])
  have same (j : Nat) (hj : j < 10 ∨ 19 < j) : m₄ j = m j := by
    simp [m₄,m₃,m₂,m₁,write,show j ≠ 13 by omega,show j ≠ 12 by omega,show j ≠ 11 by omega,
      show j ≠ 10 by omega]
  obtain ⟨t,ev,output,frame⟩ := copy_eval (m:=m₄) (src:=a) (dst:=b) (stride:=N)
    (by simp [m₄,m₃,m₂,write]) (by simp [m₄,m₃,write]) (write_same ..)
    ((same 46 (by decide)).trans len) (by omega) (by omega) last far sep pos
    (fun i => (same _ (by omega)).trans (input i)) fit
  rw [show 7*Q+8 = 1+(1+(1+(1+(7*Q+4)))) by omega]
  exact ⟨_, e₁.seq (e₂.seq (e₃.seq (e₄.seq ev))),output,
    fun j hj hv => (frame j hj hv).trans (same j hj)⟩

end MSSC.RAM.Flow.RingK
