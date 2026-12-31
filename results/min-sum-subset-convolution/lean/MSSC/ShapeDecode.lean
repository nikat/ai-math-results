import MSSC.ShapeMasks

/-! Decode the masks for both passes after computing the intersection.
The carry into bit n of (2^n - 1) + K is one exactly when K is nonzero. -/
namespace MSSC.RAM.Flow.ShapeK
open Covering Covering.Quota

variable {n H W : Nat} {m : Mem} {D : MapSpec n} {a : Mask.Addr D.bits} {g : Index n}

def decode : Cmd :=
  .seq (.op (.sub 36 4 6))
  (.seq (.op (.sub 37 5 6))
  (.seq (.op (.add 38 36 5))
  (.seq (.op (.add 5 36 37))
  (.seq (.op (.sub 4 31 3))
  (.seq (.op (.add 39 4 6))
  (.seq (.op (.div 39 39 31))
  (.seq (.op (.sub 4 4 38))
        (.op (.add 22 2 2)))))))))

private theorem carry {k N : Nat} (lt : k < N) :
    (↑((N-1+k)/N : Nat) : Int) = (if decide (k ≠ 0) then 1 else 0) := by
  by_cases z : k = 0
  · rw [Nat.div_eq_of_lt (by omega)]
    simp [z]
  · rw [Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega)]
    simp [z]

theorem decode_eval (zero : m 2 = 0) (one : m 3 = 1)
    (shift : m 4 = (mask (D.D a)).val) (key : m 5 = g.val)
    (joint : m 6 = (leftA D a g).val) (size : m 31 = ↑(2^n : Nat))
    (area : Addr H W (135*2^n)) :
    ∃ t, Eval H W decode m t 9 ∧
      t 4 = (mask (leftFree D a g)).val ∧ t 5 = (leftB D a g).val ∧ t 22 = 0 ∧
      t 36 = (mask (rightFree D a g)).val ∧ t 37 = (rightA D a g).val ∧
      t 38 = (rightTop D a g).val ∧ t 39 = (if decide ((leftA D a g).val ≠ 0) then 1 else 0) ∧
      (∀ j, j ≠ 4 → j ≠ 5 → j ≠ 22 → j < 36 ∨ 39 < j → t j = m j) := by
  have pos := Nat.two_pow_pos n
  have reg (j : Nat) (le : j ≤ 39) : Addr H W j := area.down (by omega)
  have fit (v : Index n) : Data W (v.val : Int) := (area.down (j:=v.val)
    (by have := v.isLt; omega)).data
  have r₂ := reg 2 (by decide)
  have r₄ := reg 4 (by decide)
  have r₅ := reg 5 (by decide)
  have r₆ := reg 6 (by decide)
  have r₃₁ := reg 31 (by decide)
  have r₃₆ := reg 36 (by decide)
  have r₃₇ := reg 37 (by decide)
  have r₃₈ := reg 38 (by decide)
  have r₃₉ := reg 39 (by decide)
  have le := leftA_le_mask D a g
  have lk := leftA_le_key D a g
  have lt := (leftA D a g).isLt
  let K := (leftA D a g).val
  let u := write m 36 (mask (rightFree D a g)).val
  let v := write u 37 (rightA D a g).val
  let w := write v 38 (rightTop D a g).val
  let x := write w 5 (leftB D a g).val
  let y := write x 4 (2^n-1 : Nat)
  let z := write y 39 (2^n-1+K : Nat)
  let p := write z 39 ((2^n-1+K)/2^n : Nat)
  let q := write p 4 (mask (leftFree D a g)).val
  have e₁ := Eval.binary .sub (m:=m) r₃₆ r₄ r₆ (fit (mask (rightFree D a g)))
    (by rw [Bin.apply,shift,joint,rightFree_eq,Int.natCast_sub le])
  have e₂ := Eval.binary .sub (m:=u) r₃₇ r₅ r₆ (fit (rightA D a g))
    (by simp [Bin.apply,u,write,key,joint,rightA_eq,Int.natCast_sub lk])
  have e₃ := Eval.binary .add (m:=v) r₃₈ r₃₆ r₅ (fit (rightTop D a g))
    (by simp [Bin.apply,v,u,write,key,rightFree_eq,rightTop_eq]; omega)
  have e₄ := Eval.binary .add (m:=w) r₅ r₃₆ r₃₇ (fit (leftB D a g))
    (by simp [Bin.apply,w,v,u,write,rightFree_eq,rightA_eq,leftB_eq]; omega)
  have e₅ := Eval.binary .sub (m:=x) r₄ r₃₁ (reg 3 (by decide))
    (area.down (j:=2^n-1) (by omega)).data
    (by rw [Bin.apply,Int.natCast_sub pos]; simp [x,w,v,u,write,size,one])
  have e₆ := Eval.binary .add (m:=y) r₃₉ r₄ r₆
    (area.down (j:=2^n-1+K) (by omega)).data
    (by simp [Bin.apply,y,x,w,v,u,write,joint,K])
  have e₇ := Eval.binary .div (m:=z) r₃₉ r₃₉ r₃₁
    (area.down (j:=(2^n-1+K)/2^n) (Nat.le_trans (Nat.div_le_self ..) (by omega))).data
    (by rw [Bin.apply,Int.natCast_ediv]; simp [z,y,x,w,v,u,write,size])
  have e₈ := Eval.binary .sub (m:=p) r₄ r₄ r₃₈ (fit (mask (leftFree D a g)))
    (by simp [Bin.apply,p,z,y,x,w,write,leftFree_eq]; have := (rightTop D a g).isLt; omega)
  have e₉ := Eval.binary .add (m:=q) (reg 22 (by decide)) r₂ r₂ (reg 0 (by decide)).data
    (by simp [Bin.apply,q,p,z,y,x,w,v,u,write,zero])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq e₉))))))),
    ?_,?_,write_same ..,?_,?_,?_,?_,?_⟩
  · simp [q,write]
  · simp [q,p,z,y,x,write]
  · simp [q,p,z,y,x,w,v,u,write]
  · simp [q,p,z,y,x,w,v,write]
  · simp [q,p,z,y,x,w,write]
  · rw [write_other (by decide : 39 ≠ 22),show q 39 = p 39 from write_other (by decide) _ _]
    exact carry lt
  · intro j h₄ h₅ h₂₂ hj
    simp [q,p,z,y,x,w,v,u,write,h₄,h₅,h₂₂,show j ≠ 36 by omega,show j ≠ 37 by omega,
      show j ≠ 38 by omega,show j ≠ 39 by omega]

end MSSC.RAM.Flow.ShapeK
