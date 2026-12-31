import MSSC.BankState

/-! Reload the six saved request and axis registers. Register 29 now
points to the dense output bank. The saved power remains on the tape. -/
namespace MSSC.RAM.Flow.BankK

variable {H W x b : Nat} {m v : Mem}

private def reload (src dst : Nat) : Cmd :=
  .seq (.op (.sub 11 src 3)) (.op (.load dst 11))

private def afterLoad (m v : Mem) (j dst : Nat) :=
  write (write m 11 j) dst (v dst)

private theorem reload_eval {src dst j : Nat} (regs : Addr H W 49)
    (a : src ≤ 49) (r : dst ≤ 49) (adr : Addr H W j) (high : 80 ≤ j)
    (ptr : m src = (j : Int)+1) (one : m 3 = 1)
    (cell : m j = v dst) (fit : Data W (v dst)) :
    Eval H W (reload src dst) m (afterLoad m v j dst) 2 := by
  have scratch := regs.down (j:=11) (by decide)
  have dec := Eval.binary .sub (m:=m) scratch (regs.down a)
    (regs.down (by decide : 3 ≤ 49)) adr.data (by simp [Bin.apply,ptr,one])
  have read := Eval.load (m:=write m 11 j) (regs.down r) scratch adr fit
    (write_same ..) (by simp [write,show j ≠ 11 by omega,cell])
  exact dec.seq read

def restore : Cmd :=
  .seq (reload 49 24)
  (.seq (reload 11 25)
  (.seq (reload 11 32)
  (.seq (reload 11 40)
  (.seq (reload 11 41)
  (.seq (reload 11 42)
        (.op (.add 29 27 2)))))))

theorem restore_eval (ptr : m 49 = x) (one : m 3 = 1) (zero : m 2 = 0)
    (out : m 27 = b) (saved : Saved v m x) (fits : Fit W v)
    (bank : Addr H W b) (lo : 87 ≤ x) (last : Addr H W x) :
    ∃ t, Eval H W restore m t 13 ∧ t 29 = b ∧
      (∀ j, j = 24 ∨ j = 25 ∨ j = 32 ∨ 40 ≤ j ∧ j ≤ 42 → t j = v j) ∧
      (∀ j, j ≠ 11 → j ≠ 29 → j ≠ 24 → j ≠ 25 → j ≠ 32 →
        (j < 40 ∨ 42 < j) → t j = m j) := by
  have regs := last.down (j:=49) (by omega)
  let u₁ := afterLoad m v (x-1) 24
  let u₂ := afterLoad u₁ v (x-2) 25
  let u₃ := afterLoad u₂ v (x-3) 32
  let u₄ := afterLoad u₃ v (x-4) 40
  let u₅ := afterLoad u₄ v (x-5) 41
  let u₆ := afterLoad u₅ v (x-6) 42
  have e₁ := reload_eval (src:=49) regs (by decide) (by decide : 24 ≤ 49)
    (last.down (j:=x-1) (by omega)) (by omega) (by rw [ptr]; omega) one saved.ptr fits.ptr
  have e₂ := reload_eval (m:=u₁) (src:=11) regs (by decide) (by decide : 25 ≤ 49)
    (last.down (j:=x-2) (by omega)) (by omega)
    (by simp [u₁,afterLoad,write]; omega) (by simp [u₁,afterLoad,write,one])
    (by simp [u₁,afterLoad,write,show x-2 ≠ 11 by omega,show x-2 ≠ 24 by omega,saved.len])
    fits.len
  have e₃ := reload_eval (m:=u₂) (src:=11) regs (by decide) (by decide : 32 ≤ 49)
    (last.down (j:=x-3) (by omega)) (by omega)
    (by simp [u₂,afterLoad,write]; omega) (by simp [u₂,u₁,afterLoad,write,one])
    (by simp [u₂,u₁,afterLoad,write,show x-3 ≠ 11 by omega,show x-3 ≠ 24 by omega,
      show x-3 ≠ 25 by omega,saved.bits]) fits.bits
  have e₄ := reload_eval (m:=u₃) (src:=11) regs (by decide) (by decide : 40 ≤ 49)
    (last.down (j:=x-4) (by omega)) (by omega)
    (by simp [u₃,afterLoad,write]; omega) (by simp [u₃,u₂,u₁,afterLoad,write,one])
    (by simp [u₃,u₂,u₁,afterLoad,write,show x-4 ≠ 11 by omega,show x-4 ≠ 24 by omega,
      show x-4 ≠ 25 by omega,show x-4 ≠ 32 by omega,saved.left]) fits.left
  have e₅ := reload_eval (m:=u₄) (src:=11) regs (by decide) (by decide : 41 ≤ 49)
    (last.down (j:=x-5) (by omega)) (by omega)
    (by simp [u₄,afterLoad,write]; omega) (by simp [u₄,u₃,u₂,u₁,afterLoad,write,one])
    (by simp [u₄,u₃,u₂,u₁,afterLoad,write,show x-5 ≠ 11 by omega,show x-5 ≠ 24 by omega,
      show x-5 ≠ 25 by omega,show x-5 ≠ 32 by omega,show x-5 ≠ 40 by omega,saved.right])
    fits.right
  have e₆ := reload_eval (m:=u₅) (src:=11) regs (by decide) (by decide : 42 ≤ 49)
    (last.down (j:=x-6) (by omega)) (by omega)
    (by simp [u₅,afterLoad,write]; omega) (by simp [u₅,u₄,u₃,u₂,u₁,afterLoad,write,one])
    (by simp [u₅,u₄,u₃,u₂,u₁,afterLoad,write,show x-6 ≠ 11 by omega,show x-6 ≠ 24 by omega,
      show x-6 ≠ 25 by omega,show x-6 ≠ 32 by omega,show x-6 ≠ 40 by omega,
      show x-6 ≠ 41 by omega,saved.target]) fits.target
  have e₇ := Eval.binary .add (m:=u₆) (regs.down (j:=29) (by decide))
    (regs.down (j:=27) (by decide)) (regs.down (j:=2) (by decide)) bank.data
    (by simp [Bin.apply,u₆,u₅,u₄,u₃,u₂,u₁,afterLoad,write,out,zero])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq e₇))))),write_same ..,?_,?_⟩
  · intro j hj
    have : j = 24 ∨ j = 25 ∨ j = 32 ∨ j = 40 ∨ j = 41 ∨ j = 42 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [u₆,u₅,u₄,u₃,u₂,u₁,afterLoad,write]
  · intro j a b c d e f
    simp [u₆,u₅,u₄,u₃,u₂,u₁,afterLoad,write,a,b,c,d,e,
      show j ≠ 40 by omega,show j ≠ 41 by omega,show j ≠ 42 by omega]

end MSSC.RAM.Flow.BankK
