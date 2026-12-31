import MSSC.WalkDecodeLoop

/-! Decode the counter at register 13 into left and right masks in
registers 14 and 15. All code and register numbers are independent of
the input size, including the empty universe. -/
namespace MSSC.RAM.Flow.Walk
variable {n t H W : Nat} {m : Mem}

def decodeInit : Cmd :=
  .seq (.op (.literal 14 0))
  (.seq (.op (.literal 15 0))
  (.seq (.op (.add 16 13 2))
  (.seq (.op (.add 17 0 2))
        (.op (.literal 18 3)))))

def decode : Cmd := .seq decodeInit decodeLoop

theorem decodeInit_eval (sz : m 0 = n) (z : m 2 = 0) (o : m 3 = 1) (num : m 13 = t)
    (small : t < 3^n) (reg : Addr H W 23) (bits : 2*n+14 ≤ W) :
    ∃ u, Eval H W decodeInit m u 5 ∧ Decoding u n t 0 0 ∧
      ∀ j, j < 14 ∨ 24 ≤ j → u j = m j := by
  have a₀ : Addr H W 0 := reg.down (by decide)
  have a₂ : Addr H W 2 := reg.down (by decide)
  have a₁₃ : Addr H W 13 := reg.down (by decide)
  have a₁₄ : Addr H W 14 := reg.down (by decide)
  have a₁₅ : Addr H W 15 := reg.down (by decide)
  have a₁₆ : Addr H W 16 := reg.down (by decide)
  have a₁₇ : Addr H W 17 := reg.down (by decide)
  have a₁₈ : Addr H W 18 := reg.down (by decide)
  have e₁ := Eval.op (Single.literal (m:=m) (x:=0) a₁₄ a₀.data)
  let m₁ := write m 14 0
  have e₂ := Eval.op (Single.literal (m:=m₁) (x:=0) a₁₅ a₀.data)
  let m₂ := write m₁ 15 0
  have e₃ := Eval.binary .add (m:=m₂) a₁₆ a₁₃ a₂ (data_trits bits (Nat.le_of_lt small))
    (by simp [Bin.apply,m₂,m₁,write,num,z])
  let m₃ := write m₂ 16 t
  have e₄ := Eval.binary .add (m:=m₃) a₁₇ a₀ a₂ (data_mask bits (Nat.le_of_lt Nat.lt_two_pow_self))
    (by simp [Bin.apply,m₃,m₂,m₁,write,sz,z])
  let m₄ := write m₃ 17 n
  have e₅ := Eval.op (Single.literal (m:=m₄) (x:=3) a₁₈ (data_literal reg 3 (by decide)))
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_⟩
  · constructor <;> simp [m₄,m₃,m₂,m₁,write,z,o]
  · intro j hj
    simp [m₄,m₃,m₂,m₁,write,show j ≠ 14 by omega,show j ≠ 15 by omega,
      show j ≠ 16 by omega,show j ≠ 17 by omega,show j ≠ 18 by omega]

theorem decode_exact (sz : m 0 = n) (z : m 2 = 0) (o : m 3 = 1) (num : m 13 = t)
    (small : t < 3^n) (high : 256*2^n ≤ H) (bits : 2*n+14 ≤ W) :
    ∃ u, Eval H W decode m u (15*n+6) ∧ u 14 = ↑(cut n t).2.val ∧
      u 15 = ↑(other (cut n t).1 (cut n t).2).val ∧
      ∀ j, j < 14 ∨ 24 ≤ j → u j = m j := by
  have reg : Addr H W 23 := by
    have := Nat.two_pow_pos n
    exact ⟨by omega,by change 6 ≤ W; omega⟩
  obtain ⟨v,beginning,h,frame⟩ := decodeInit_eval sz z o num small reg bits
  obtain ⟨u,loop,x,y,keep⟩ := decodeLoop_eval reg bits h (Nat.zero_add n) small
    (by decide) (by decide)
  rw [show 15*n+6 = 5+(15*n+1) by omega,left_value,right_value]
  simp only [Nat.mul_zero,Nat.zero_add] at x y
  exact ⟨u,beginning.seq loop,x,y,fun j hj => (keep j hj).trans (frame j hj)⟩

theorem decode_eval (sz : m 0 = n) (z : m 2 = 0) (o : m 3 = 1) (num : m 13 = t)
    (small : t < 3^n) (high : 256*2^n ≤ H) (bits : 2*n+14 ≤ W) :
    ∃ u l, l ≤ 24*n+12 ∧ Eval H W decode m u l ∧ u 14 = ↑(cut n t).2.val ∧
      u 15 = ↑(other (cut n t).1 (cut n t).2).val ∧
      ∀ j, j < 14 ∨ 24 ≤ j → u j = m j := by
  obtain ⟨u,h⟩ := decode_exact sz z o num small high bits
  exact ⟨u,15*n+6,by omega,h⟩

end MSSC.RAM.Flow.Walk
