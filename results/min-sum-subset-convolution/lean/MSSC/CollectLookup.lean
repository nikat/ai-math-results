import MSSC.DonorCore

/-! Read one dense count. Euclidean division reduces the signed
target to a nonnegative column within the selected row. -/
namespace MSSC.RAM.Flow.CollectK

variable {H W row addr base V count : Nat} {z : Int} {m : Mem}

def lookup : Cmd :=
  .seq (.op (.load 11 16))
  (.seq (.op (.div 12 11 46))
  (.seq (.op (.mul 12 12 46))
  (.seq (.op (.sub 11 11 12))
  (.seq (.op (.mul 12 15 46))
  (.seq (.op (.add 11 12 11))
  (.seq (.op (.add 11 29 11)) (.op (.load 19 11))))))))

theorem lookup_eval (ri : m 15 = row) (ptr : m 16 = addr) (table : m 29 = base)
    (modulus : m 46 = V) (pos : 0 < V) (target : m addr = z)
    (out : m (base+(row*V+(Cyclic.key pos z).val)) = count)
    (regs : Addr H W 79) (src : Addr H W addr)
    (lo : 80 ≤ base+(row*V+(Cyclic.key pos z).val))
    (dst : Addr H W (base+(row*V+(Cyclic.key pos z).val)))
    (dc : Data W (count : Int)) (dz : Data W z) (dq : Data W (z / V))
    (dm : Data W ((z / V) * V)) :
    ∃ t, Eval H W lookup m t 8 ∧ t 19 = count ∧
      (∀ j, j < 11 ∨ 14 < j → j ≠ 19 → t j = m j) := by
  let r := (Cyclic.key pos z).val
  let offset := row*V+r
  have reg (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  have a := reg 11 (by decide)
  have b := reg 12 (by decide)
  have v := reg 46 (by decide)
  have far : 80 ≤ base+offset := lo
  have off : Addr H W offset := dst.down (Nat.le_add_left _ _)
  let m₁ := write m 11 z
  let m₂ := write m₁ 12 (z / V)
  let m₃ := write m₂ 12 ((z / V) * V)
  let m₄ := write m₃ 11 r
  let m₅ := write m₄ 12 (row*V : Nat)
  let m₆ := write m₅ 11 offset
  let m₇ := write m₆ 11 (base+offset : Nat)
  have e₁ := Eval.load a (reg 16 (by decide)) src dz ptr target
  have e₂ := Eval.binary .div (m:=m₁) b a v dq
    (by simp [Bin.apply,m₁,write,modulus])
  have e₃ := Eval.binary .mul (m:=m₂) b b v dm
    (by simp [Bin.apply,m₂,m₁,write,modulus])
  have e₄ := Eval.binary .sub (m:=m₃) a a b (off.down (j:=r) (Nat.le_add_left _ _)).data
    (by simp [Bin.apply,m₃,m₂,m₁,write,r,Cyclic.key_cast,Int.emod_def,Int.mul_comm])
  have e₅ := Eval.binary .mul (m:=m₄) b (reg 15 (by decide)) v
    (off.down (j:=row*V) (Nat.le_add_right _ _)).data
    (by simp [Bin.apply,m₄,m₃,m₂,m₁,write,ri,modulus])
  have e₆ := Eval.binary .add (m:=m₅) a b a off.data
    (by simp [Bin.apply,m₅,m₄,write,offset])
  have e₇ := Eval.binary .add (m:=m₆) a (reg 29 (by decide)) a dst.data
    (by simp [Bin.apply,m₆,m₅,m₄,m₃,m₂,m₁,write,table,offset,r])
  have read : m₇ (base+offset) = count := by
    simp only [m₇,m₆,m₅,m₄,m₃,m₂,m₁,write_other (show base+offset ≠ 11 by omega),
      write_other (show base+offset ≠ 12 by omega)]
    exact out
  have e₈ := Eval.load (m:=m₇) (reg 19 (by decide)) a dst dc (write_same ..) read
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈)))))),
    write_same ..,?_⟩
  intro j hj ne
  simp [m₇,m₆,m₅,m₄,m₃,m₂,m₁,write,show j ≠ 11 by omega,show j ≠ 12 by omega,ne]

end MSSC.RAM.Flow.CollectK
