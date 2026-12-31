import MSSC.FlowStep

/-! Read values of the current labels from the three input tables.
A left record carries the target difference and the positive target
tag. A right record carries its input value and nonpositive tag. -/
namespace MSSC.RAM.Flow.GatherK

variable {H W i j x y z : Nat} {X Y Z : Int} {m : Mem}

def left : Cmd :=
  .seq (.op (.add 15 40 13))
  (.seq (.op (.load 15 15))
  (.seq (.op (.add 17 42 14))
  (.seq (.op (.load 17 17))
  (.seq (.op (.sub 15 17 15)) (.op (.add 16 14 3))))))

def right : Cmd :=
  .seq (.op (.add 15 41 13))
  (.seq (.op (.load 15 15)) (.op (.sub 16 2 13)))

theorem left_eval (fst : m 13 = i) (snd : m 14 = j) (px : m 40 = x) (pz : m 42 = z)
    (one : m 3 = 1) (vx : m (x+i) = X) (vz : m (z+j) = Z)
    (regs : Addr H W 46) (lx : 80 ≤ x) (lz : 80 ≤ z)
    (ax : Addr H W (x+i)) (az : Addr H W (z+j))
    (dx : Data W X) (dz : Data W Z) (diff : Data W (Z-X)) (tag : Data W ((j : Int)+1)) :
    ∃ t, Eval H W left m t 6 ∧ t 15 = Z-X ∧ t 16 = (j : Int)+1 ∧
      (∀ k, k ≠ 15 → k ≠ 16 → k ≠ 17 → t k = m k) := by
  have r₁₄ := regs.down (j:=14) (by decide)
  have r₁₅ := regs.down (j:=15) (by decide)
  have r₁₇ := regs.down (j:=17) (by decide)
  let a := write m 15 (x+i : Nat)
  let b := write a 15 X
  let c := write b 17 (z+j : Nat)
  let d := write c 17 Z
  let e := write d 15 (Z-X)
  have e₁ := Eval.binary .add (m:=m) r₁₅ (regs.down (j:=40) (by decide))
    (regs.down (j:=13) (by decide)) ax.data (by simp [Bin.apply,px,fst])
  have e₂ := Eval.load (m:=a) r₁₅ r₁₅ ax dx (write_same ..)
    (by simp [a,write,show x+i ≠ 15 by omega,vx])
  have e₃ := Eval.binary .add (m:=b) r₁₇ (regs.down (j:=42) (by decide)) r₁₄ az.data
    (by simp [Bin.apply,b,a,write,pz,snd])
  have e₄ := Eval.load (m:=c) r₁₇ r₁₇ az dz (write_same ..)
    (by simp [c,b,a,write,show z+j ≠ 17 by omega,show z+j ≠ 15 by omega,vz])
  have e₅ := Eval.binary .sub (m:=d) r₁₅ r₁₇ r₁₅ diff (by simp [Bin.apply,d,c,b,write])
  have e₆ := Eval.binary .add (m:=e) (regs.down (j:=16) (by decide)) r₁₄
    (regs.down (j:=3) (by decide)) tag (by simp [Bin.apply,e,d,c,b,a,write,snd,one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,write_same ..,?_⟩
  · simp [e,write]
  · intro k h₁ h₂ h₃
    simp [e,d,c,b,a,write,h₁,h₂,h₃]

theorem right_eval (fst : m 13 = i) (py : m 41 = y) (zero : m 2 = 0)
    (vy : m (y+i) = Y) (regs : Addr H W 46) (ly : 80 ≤ y) (ay : Addr H W (y+i))
    (dy : Data W Y) (tag : Data W (-(i : Int))) :
    ∃ t, Eval H W right m t 3 ∧ t 15 = Y ∧ t 16 = -(i : Int) ∧
      (∀ k, k ≠ 15 → k ≠ 16 → k ≠ 17 → t k = m k) := by
  have r₁₃ := regs.down (j:=13) (by decide)
  have r₁₅ := regs.down (j:=15) (by decide)
  let a := write m 15 (y+i : Nat)
  let b := write a 15 Y
  have e₁ := Eval.binary .add (m:=m) r₁₅ (regs.down (j:=41) (by decide)) r₁₃ ay.data
    (by simp [Bin.apply,py,fst])
  have e₂ := Eval.load (m:=a) r₁₅ r₁₅ ay dy (write_same ..)
    (by simp [a,write,show y+i ≠ 15 by omega,vy])
  have e₃ := Eval.binary .sub (m:=b) (regs.down (j:=16) (by decide))
    (regs.down (j:=2) (by decide)) r₁₃ tag (by simp [Bin.apply,b,a,write,zero,fst])
  refine ⟨_,e₁.seq (e₂.seq e₃),?_,write_same ..,?_⟩
  · simp [b,write]
  · intro k h₁ h₂ _
    simp [b,a,write,h₁,h₂]

end MSSC.RAM.Flow.GatherK
