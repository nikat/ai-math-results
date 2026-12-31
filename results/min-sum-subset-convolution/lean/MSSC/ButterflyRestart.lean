import MSSC.ButterflyTransform

/-! Initialize an in-place transform using only a base pointer and a
dimension. A subsequent transform reuses the completed block length
as its initial block count, either in place or in the next array. -/
namespace MSSC.RAM.Flow.Butterfly
variable {n p q i H W : Nat} {m : Mem}

def restart (i : Nat) : Cmd :=
  .seq (.op (.add 10 10 i))
  (.seq (.op (.add 11 15 2))
  (.seq (.op (.add 13 12 2))
        (.op (.literal 12 1))))

theorem restart_eval (reg : Regs m p 0 n) (dim : m 15 = n) (next : m 10 + m i = ↑q)
    (src : Addr H W i) (far : 64 ≤ q) (last : Addr H W (q+2^n)) :
    ∃ t, Eval H W (restart i) m t 4 ∧ Regs t q n 0 ∧
      (∀ j, j < 10 ∨ 13 < j → t j = m j) := by
  have dst : Addr H W q := last.down (Nat.le_add_right ..)
  have len : Addr H W (2^n) := last.down (Nat.le_add_left ..)
  have bits : Addr H W n := len.down (Nat.le_of_lt Nat.lt_two_pow_self)
  have a₂ : Addr H W 2 := dst.down (by omega)
  have a₁₀ : Addr H W 10 := dst.down (by omega)
  have a₁₁ : Addr H W 11 := dst.down (by omega)
  have a₁₂ : Addr H W 12 := dst.down (by omega)
  have a₁₃ : Addr H W 13 := dst.down (by omega)
  have a₁₅ : Addr H W 15 := dst.down (by omega)
  have step := Eval.binary .add (m:=m) a₁₀ a₁₀ src dst.data next
  let m₁ := write m 10 q
  have count := Eval.binary .add (m:=m₁) a₁₁ a₁₅ a₂ bits.data (by
    simp [m₁,write,Bin.apply,dim,reg.z])
  let m₂ := write m₁ 11 n
  have num := Eval.binary .add (m:=m₂) a₁₃ a₁₂ a₂ len.data (by
    simp [m₂,m₁,write,Bin.apply,reg.size,reg.z])
  let m₃ := write m₂ 13 (↑(2^n : Nat))
  have size := Eval.op (Single.literal (m:=m₃) (x:=1) a₁₂ (dst.down (j:=1) (by omega)).data)
  refine ⟨_,step.seq (count.seq (num.seq size)),?_,?_⟩
  · constructor <;> simp [m₃,m₂,m₁,write,reg.z,reg.o,reg.two]
  · intro j free
    simp [m₃,m₂,m₁,write,show j ≠ 10 by omega,show j ≠ 11 by omega,
      show j ≠ 12 by omega,show j ≠ 13 by omega]

private def doubleCount : Cmd := .seq (.op (.add 13 13 13)) (.op (.sub 11 11 3))

private theorem double_eval {r d : Nat}
    (z : m 2 = 0) (o : m 3 = 1) (count : m 11 = r) (acc : m 13 = ↑(2^d : Nat))
    (reg : Addr H W 13) (len : Addr H W (2^n)) (size : d+r = n) :
    ∃ t, Eval H W (.loop 11 2 doubleCount) m t (4*r+1) ∧ t 13 = ↑(2^n : Nat) ∧
      (∀ j, j ≠ 11 → j ≠ 13 → t j = m j) := by
  have a₂ : Addr H W 2 := reg.down (by decide)
  have a₃ : Addr H W 3 := reg.down (by decide)
  have a₁₁ : Addr H W 11 := reg.down (by decide)
  induction r generalizing d m with
  | zero =>
    rw [Nat.add_zero] at size
    exact ⟨m,.done a₁₁ (by simp [count]),size ▸ acc,fun _ _ _ => rfl⟩
  | succ r ih =>
    have more : Addr H W (2^(d+1)) :=
      len.down (Nat.pow_le_pow_right (by decide) (by omega))
    have num : Addr H W r := len.down
      (Nat.le_trans (by omega : r ≤ n) (Nat.le_of_lt Nat.lt_two_pow_self))
    have add := Eval.binary .add (m:=m) reg reg reg more.data (by
      simp only [Bin.apply,acc,Nat.pow_succ,Nat.mul_two,Int.natCast_add])
    let m₁ := write m 13 (↑(2^(d+1) : Nat))
    have dec := Eval.binary .sub (m:=m₁) a₁₁ a₁₁ a₃ num.data (by
      simp [m₁,write,Bin.apply,o,count])
    let m₂ := write m₁ 11 r
    have vz : m₂ 2 = 0 := by simp [m₂,m₁,write,z]
    obtain ⟨t,ev,out,keep⟩ := ih (d:=d+1) vz (by simp [m₂,m₁,write,o])
      (by simp [m₂]) (by simp [m₂,m₁,write]) (by omega)
    refine ⟨t,?_,out,?_⟩
    · rw [show 4*(r+1)+1 = 1+2+1+(4*r+1) by omega]
      exact .again a₁₁ (by rw [count]; omega) (add.seq dec) a₂ (Int.le_of_eq vz) ev
    · intro j h₁₁ h₁₃
      rw [keep j h₁₁ h₁₃]
      simp [m₂,m₁,write,h₁₁,h₁₃]

private def loadRegs : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.literal 14 2))
  (.seq (.op (.add 11 15 2))
  (.seq (.op (.literal 12 1))
        (.op (.literal 13 1))))))

def initCode : Cmd :=
  .seq loadRegs (.seq (.loop 11 2 doubleCount) (.op (.add 11 15 2)))

theorem init_eval (ptr : m 10 = p) (dim : m 15 = n) (far : 64 ≤ p)
    (last : Addr H W (p+2^n)) :
    ∃ t, Eval H W initCode m t (4*n+8) ∧ Regs t p n 0 ∧
      (∀ j, j < 2 ∨ 3 < j ∧ j < 11 ∨ 14 < j → t j = m j) := by
  have addr : Addr H W p := last.down (Nat.le_add_right ..)
  have len : Addr H W (2^n) := last.down (Nat.le_add_left ..)
  have bits : Addr H W n := len.down (Nat.le_of_lt Nat.lt_two_pow_self)
  have a₂ : Addr H W 2 := addr.down (by omega)
  have a₃ : Addr H W 3 := addr.down (by omega)
  have a₁₁ : Addr H W 11 := addr.down (by omega)
  have a₁₂ : Addr H W 12 := addr.down (by omega)
  have a₁₃ : Addr H W 13 := addr.down (by omega)
  have a₁₄ : Addr H W 14 := addr.down (by omega)
  have a₁₅ : Addr H W 15 := addr.down (by omega)
  have one : Data W 1 := (a₂.down (j:=1) (by decide)).data
  have e₁ := Eval.op (Single.literal (m:=m) (x:=0) a₂ (a₂.down (j:=0) (by decide)).data)
  let m₁ := write m 2 0
  have e₂ := Eval.op (Single.literal (m:=m₁) a₃ one)
  let m₂ := write m₁ 3 1
  have e₃ := Eval.op (Single.literal (m:=m₂) (x:=2) a₁₄ a₂.data)
  let m₃ := write m₂ 14 2
  have e₄ := Eval.binary .add (m:=m₃) a₁₁ a₁₅ a₂ bits.data (by
    simp [m₃,m₂,m₁,write,Bin.apply,dim])
  let m₄ := write m₃ 11 n
  have e₅ := Eval.op (Single.literal (m:=m₄) a₁₂ one)
  let m₅ := write m₄ 12 1
  have e₆ := Eval.op (Single.literal (m:=m₅) a₁₃ one)
  let u := write m₅ 13 1
  have pre : Eval H W loadRegs m u 6 := e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆))))
  have z : u 2 = 0 := by simp [u,m₅,m₄,m₃,m₂,m₁,write]
  have o : u 3 = 1 := by simp [u,m₅,m₄,m₃,m₂,write]
  have same (j : Nat) (free : j < 2 ∨ 3 < j ∧ j < 11 ∨ 14 < j) : u j = m j := by
    simp [u,m₅,m₄,m₃,m₂,m₁,write,show j ≠ 2 by omega,show j ≠ 3 by omega,
      show j ≠ 14 by omega,show j ≠ 11 by omega,show j ≠ 12 by omega,show j ≠ 13 by omega]
  obtain ⟨v,loop,num,keep⟩ := double_eval (r:=n) (d:=0) z o
    (by simp [u,m₅,m₄,write]) (by simp [u]) a₁₃ len (Nat.zero_add n)
  have vz := (keep 2 (by decide) (by decide)).trans z
  have vd := (keep 15 (by decide) (by decide)).trans ((same 15 (by decide)).trans dim)
  have reset := Eval.binary .add (m:=v) a₁₁ a₁₅ a₂ bits.data (by simp [Bin.apply,vd,vz])
  rw [show 4*n+8 = 6+(4*n+1+1) by omega]
  refine ⟨_,pre.seq (loop.seq reset),?_,?_⟩
  · constructor
    · simp [write,vz]
    · rw [write_other (by decide),keep _ (by decide) (by decide),o]
    · rw [write_other (by decide),keep _ (by decide) (by decide),same _ (by decide),ptr]
    · simp
    · rw [write_other (by decide),keep _ (by decide) (by decide)]
      simp [u,m₅,write]
    · rw [write_other (by decide),num]
    · rw [write_other (by decide),keep _ (by decide) (by decide)]
      simp [u,m₅,m₄,m₃,write]
  · intro j free
    rw [write_other (by omega),keep _ (by omega) (by omega),same j free]

end MSSC.RAM.Flow.Butterfly
