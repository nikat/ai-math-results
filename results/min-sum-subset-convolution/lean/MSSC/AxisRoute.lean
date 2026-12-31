import MSSC.AxisMode

/-! Select the source table and its direction. The header uses the
same number of instructions for every choice of role and direction. -/
namespace MSSC.RAM.Flow.AxisK
open Covering

variable {n H W d : Nat} {m : Mem}

def route (j : Tint) (rev : Bool) (d : Nat) : Cmd :=
  .seq (.op (.literal 4 (coeff j rev)))
  (.seq (.op (.mul 4 4 15))
  (.seq (.op (.literal 14 (bias j rev)))
  (.seq (.op (.add 4 4 14))
  (.seq (.op (.literal 5 (stride j rev)))
  (.seq (.op (.literal 6 (divisor j)))
  (.seq (.op (.literal 7 (sign j rev)))
  (.seq (.op (.add 11 15 2))
  (.seq (.op (.literal 12 d))
  (.seq (.op (.mul 12 12 15))
        (.op (.literal 13 0)))))))))))

private theorem route_limits : ∀ (j : Tint) (rev : Bool),
    1 ≤ coeff j rev ∧ coeff j rev ≤ 132 ∧ -1 ≤ bias j rev ∧
    (coeff j rev : Int) + bias j rev ≤ 132 ∧ (bias j rev).natAbs ≤ 64 ∧
    (stride j rev).natAbs ≤ 3 ∧ (divisor j).natAbs ≤ 2 ∧ (sign j rev).natAbs ≤ 1 := by
  decide

private theorem route_pointer (n : Nat) (j : Tint) (rev : Bool) :
    (↑(coeff j rev * 2^n : Nat) : Int) + bias j rev = ↑(pointer n j rev 0) ∧
    pointer n j rev 0 ≤ 132*2^n := by
  obtain ⟨pos,hi,lo,upper,_⟩ := route_limits j rev
  have hn := Nat.two_pow_pos n
  have low := Nat.le_mul_of_pos_right (coeff j rev) hn
  have high := Nat.le_mul_of_pos_right (132-coeff j rev) hn
  rw [Nat.sub_mul] at high
  have high' := Nat.mul_le_mul_right (2^n) hi
  simp only [pointer,Int.natCast_zero,Int.mul_zero,Int.add_zero]
  omega

theorem route_eval (j : Tint) (rev : Bool) (z : m 2 = 0) (size : m 15 = ↑(2^n : Nat))
    (hi : d ≤ 134) (last : Addr H W (135*2^n)) :
    ∃ t, Eval H W (route j rev d) m t 11 ∧
      t 4 = ↑(pointer n j rev 0) ∧ t 5 = stride j rev ∧ t 6 = divisor j ∧
      t 7 = sign j rev ∧ t 11 = ↑(2^n : Nat) ∧ t 12 = ↑(d*2^n : Nat) ∧ t 13 = 0 ∧
      (∀ i, i < 4 ∨ 8 ≤ i ∧ i ≤ 10 ∨ 15 ≤ i → t i = m i) := by
  have pos := Nat.two_pow_pos n
  have reg (i : Nat) (h : i ≤ 134) : Addr H W i := last.down (by omega)
  have small (v : Int) (h : v.natAbs ≤ 64) : Data W v :=
    (reg v.natAbs (by omega)).width
  obtain ⟨_,hc,_,_,hb,hs,hd,hv⟩ := route_limits j rev
  obtain ⟨eq,le⟩ := route_pointer n j rev
  have hp := Nat.mul_le_mul_right (2^n) hc
  have hout := Nat.mul_le_mul_right (2^n) hi
  have r₄ := reg 4 (by decide)
  have r₁₂ := reg 12 (by decide)
  have r₁₄ := reg 14 (by decide)
  have r₁₅ := reg 15 (by decide)
  let a := write m 4 (coeff j rev)
  let b := write a 4 (coeff j rev * 2^n : Nat)
  let c := write b 14 (bias j rev)
  let e := write c 4 (pointer n j rev 0)
  let f := write e 5 (stride j rev)
  let g := write f 6 (divisor j)
  let h := write g 7 (sign j rev)
  let s := write h 11 (2^n : Nat)
  let u := write s 12 d
  let v := write u 12 (d*2^n : Nat)
  have e₁ : Eval H W (.op (.literal 4 (coeff j rev))) m a 1 :=
    .op (.literal r₄ (reg _ (by omega)).data)
  have e₂ := Eval.binary .mul (m:=a) r₄ r₄ r₁₅
    (last.down (j:=coeff j rev * 2^n) (by omega)).data
    (by simp [Bin.apply,a,write,size])
  have e₃ : Eval H W (.op (.literal 14 (bias j rev))) b c 1 :=
    .op (.literal r₁₄ (small _ hb))
  have e₄ := Eval.binary .add (m:=c) r₄ r₄ r₁₄
    (last.down (j:=pointer n j rev 0) (by omega)).data
    (by simp only [Bin.apply,c,b,write_other (by decide : 4 ≠ 14),write_same,eq])
  have e₅ : Eval H W (.op (.literal 5 (stride j rev))) e f 1 :=
    .op (.literal (reg _ (by decide)) (small _ (by omega)))
  have e₆ : Eval H W (.op (.literal 6 (divisor j))) f g 1 :=
    .op (.literal (reg _ (by decide)) (small _ (by omega)))
  have e₇ : Eval H W (.op (.literal 7 (sign j rev))) g h 1 :=
    .op (.literal (reg _ (by decide)) (small _ (by omega)))
  have e₈ := Eval.binary .add (m:=h) (reg 11 (by decide)) r₁₅ (reg 2 (by decide))
    (last.down (j:=2^n) (by omega)).data
    (by simp [Bin.apply,h,g,f,e,c,b,a,write,size,z])
  have e₉ : Eval H W (.op (.literal 12 d)) s u 1 := .op (.literal r₁₂ (reg d hi).data)
  have e₁₀ := Eval.binary .mul (m:=u) r₁₂ r₁₂ r₁₅ (last.down (j:=d*2^n) (by omega)).data
    (by simp [Bin.apply,u,s,h,g,f,e,c,b,a,write,size])
  have e₁₁ : Eval H W (.op (.literal 13 0)) v (write v 13 0) 1 :=
    .op (.literal (reg _ (by decide)) (reg 0 (by decide)).data)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq
    (e₇.seq (e₈.seq (e₉.seq (e₁₀.seq e₁₁))))))))),?_,?_,?_,?_,?_,?_,write_same ..,?_⟩
  · simp [v,u,s,h,g,f,e,write]
  · simp [v,u,s,h,g,f,write]
  · simp [v,u,s,h,g,write]
  · simp [v,u,s,h,write]
  · simp [v,u,s,write]
  · simp [v,write]
  · intro i safe
    simp [v,u,s,h,g,f,e,c,b,a,write,show i ≠ 4 by omega,show i ≠ 5 by omega,
      show i ≠ 6 by omega,show i ≠ 7 by omega,show i ≠ 11 by omega,show i ≠ 12 by omega,
      show i ≠ 13 by omega,show i ≠ 14 by omega]

end MSSC.RAM.Flow.AxisK
