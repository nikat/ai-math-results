import MSSC.WalkMarkData

/-!
Read both scaled words and their minimum. Registers 16 and 17 finish
with the residual and record pointer. Register 18 holds the residual
minus one for the branch. The read pass leaves the data arrays intact.
-/
namespace MSSC.RAM.Flow.Walk

def readDelta : Cmd :=
  .seq (.op (.add 16 4 14))
  (.seq (.op (.load 16 16))
  (.seq (.op (.add 17 5 15))
  (.seq (.op (.load 17 17))
  (.seq (.op (.add 16 16 17))
  (.seq (.op (.add 17 14 15))
  (.seq (.op (.mul 17 17 7))
  (.seq (.op (.add 17 6 17))
  (.seq (.op (.load 18 17))
  (.seq (.op (.add 18 18 18))
  (.seq (.op (.sub 16 16 18))
        (.op (.sub 18 16 3))))))))))))

theorem readDelta_eval {n β k H W : Nat} {f g : Table n} {m : Mem} {i a : Index n}
    (cur : Scale.Scaled β k f g m) (hk : k ≤ β) (ha : Valid i a)
    (o : m 3 = 1) (lf : m 4 = ↑(Scale.start n)) (rg : m 5 = ↑(Scale.start n+2^n : Nat))
    (dest : m 6 = ↑(recordAddr n 0)) (stride : m 7 = 3)
    (x : m 14 = ↑a.val) (y : m 15 = ↑(other i a).val)
    (high : 256*2^n ≤ H) (bits : n+4*β+14 ≤ W) :
    ∃ t, Eval H W readDelta m t 12 ∧ t 16 = delta β k f g m i a ∧
      t 17 = ↑(recordAddr n i.val) ∧ t 18 = delta β k f g m i a - 1 ∧
      ∀ j, j < 16 ∨ 32 ≤ j → t j = m j := by
  have val := mark_data cur hk i a bits
  have last : Addr H W (Scale.start n+2*2^n) := Scale.last_addr n high (by omega)
  have far : 64 ≤ Scale.start n := by unfold Scale.start; have := Pack.base_room n; omega
  have stop := Refine.end_addr n high (W:=W) (by omega)
  have width (j : Nat) (hj : j ≤ 32) : Addr H W j := last.down (by omega)
  have r₃ := width 3 (by decide)
  have r₄ := width 4 (by decide)
  have r₅ := width 5 (by decide)
  have r₆ := width 6 (by decide)
  have r₇ := width 7 (by decide)
  have r₁₄ := width 14 (by decide)
  have r₁₅ := width 15 (by decide)
  have r₁₆ := width 16 (by decide)
  have r₁₇ := width 17 (by decide)
  have r₁₈ := width 18 (by decide)
  have lptr : Addr H W (Scale.start n+a.val) := last.down (by have := a.isLt; omega)
  have rptr : Addr H W (Scale.start n+2^n+(other i a).val) :=
    last.down (by have := (other i a).isLt; omega)
  have idx : Addr H W i.val := last.down (by have := i.isLt; omega)
  have off : Addr H W (3*i.val) := stop.down (by unfold recordAddr; have := i.isLt; omega)
  have recptr : Addr H W (recordAddr n i.val) :=
    stop.down (by unfold recordAddr; have := i.isLt; omega)
  have sum : a.val+(other i a).val = i.val := by
    have le : a.val ≤ i.val := Nat.le_trans (Nat.le_of_eq ha.symm) Nat.and_le_right
    exact Nat.add_sub_of_le le
  let u := Scale.word β k f a
  let v := Scale.word β k g (other i a)
  let h := m (recordAddr n i.val)
  let s₁ := write m 16 (Scale.start n+a.val : Nat)
  let s₂ := write s₁ 16 u
  let s₃ := write s₂ 17 (Scale.start n+2^n+(other i a).val : Nat)
  let s₄ := write s₃ 17 v
  let s₅ := write s₄ 16 (u+v)
  let s₆ := write s₅ 17 i.val
  let s₇ := write s₆ 17 (3*i.val : Nat)
  let s₈ := write s₇ 17 (recordAddr n i.val)
  let s₉ := write s₈ 18 h
  let s₁₀ := write s₉ 18 (2*h)
  let s₁₁ := write s₁₀ 16 (u+v-2*h)
  have e₁ := Eval.binary .add (m:=m) r₁₆ r₄ r₁₄ lptr.data (by simp [Bin.apply,lf,x])
  have e₂ := Eval.load (m:=s₁) r₁₆ r₁₆ lptr val.left (write_same ..)
    (by rw [show s₁ _ = m (Scale.start n+a.val) from write_other (by omega) _ _,cur.lword])
  have e₃ := Eval.binary .add (m:=s₂) r₁₇ r₅ r₁₅ rptr.data (by simp [Bin.apply,s₂,s₁,write,rg,y])
  have e₄ := Eval.load (m:=s₃) r₁₇ r₁₇ rptr val.right (write_same ..) (by
    let j := Scale.start n+2^n+(other i a).val
    have j16 : j ≠ 16 := by unfold j; omega
    have j17 : j ≠ 17 := by unfold j; omega
    change s₃ j = _
    simp only [s₃,s₂,s₁,write,ite_eq_right j16,ite_eq_right j17]
    exact cur.rword _)
  have e₅ := Eval.binary .add (m:=s₄) r₁₆ r₁₆ r₁₇ val.sum (by simp [Bin.apply,s₄,s₃,s₂,write,u,v])
  have e₆ := Eval.binary .add (m:=s₅) r₁₇ r₁₄ r₁₅ idx.data (by
    simp only [Bin.apply,s₅,s₄,s₃,s₂,s₁,write]
    simp [x,y,←Int.natCast_add,sum])
  have e₇ := Eval.binary .mul (m:=s₆) r₁₇ r₁₇ r₇ off.data (by
    simp [Bin.apply,s₆,s₅,s₄,s₃,s₂,s₁,write,stride,Int.mul_comm])
  have e₈ := Eval.binary .add (m:=s₇) r₁₇ r₆ r₁₇ recptr.data (by
    simp [Bin.apply,s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,dest,recordAddr])
  have e₉ := Eval.load (m:=s₈) r₁₈ r₁₇ recptr val.min (write_same ..) (by
    have a16 : recordAddr n i.val ≠ 16 := by unfold recordAddr; omega
    have a17 : recordAddr n i.val ≠ 17 := by unfold recordAddr; omega
    simp [s₈,s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,a16,a17])
  have e₁₀ := Eval.binary .add (m:=s₉) r₁₈ r₁₈ r₁₈ val.twice (by
    simp only [Bin.apply,s₉,write_same,h]; omega)
  have e₁₁ := Eval.binary .sub (m:=s₁₀) r₁₆ r₁₆ r₁₈ val.excess (by
    simp [Bin.apply,s₁₀,s₉,s₈,s₇,s₆,s₅,write,u,v,h])
  have e₁₂ := Eval.binary .sub (m:=s₁₁) r₁₈ r₁₆ r₃ val.test (by
    simp [Bin.apply,s₁₁,s₁₀,s₉,s₈,s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,u,v,h,o])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq
    (e₈.seq (e₉.seq (e₁₀.seq (e₁₁.seq e₁₂)))))))))),?_,?_,write_same ..,?_⟩
  · simp [s₁₁,write,delta,u,v,h]
  · simp [s₁₁,s₁₀,s₉,s₈,write]
  · intro j hj
    have a16 : j ≠ 16 := by omega
    have a17 : j ≠ 17 := by omega
    have a18 : j ≠ 18 := by omega
    simp [s₁₁,s₁₀,s₉,s₈,s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,a16,a17,a18]

end MSSC.RAM.Flow.Walk
