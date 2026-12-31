import MSSC.MomentDonor

/-! Decode the same two-word report used by the counting pass.
Register 24 carries its address mask. The packed cell key is retained
when reconstructing the shifted first operand. -/
namespace MSSC.RAM.Flow.MomentK
open Covering Covering.Join

variable {n H W a : Nat} {m : Mem} {T J : Index n} {D : MapSpec n} {u : Mask.Addr D.bits}
  {F : Fin n → Bool}

private def readAfter : Cmd :=
  .seq (.op (.sub 11 21 3))
  (.seq (.op (.load 7 11))
  (.seq (.op (.sub 7 2 7))
  (.seq (.op (.add 23 4 2))
  (.seq (.op (.add 4 24 2))
  (.seq (.op (.sub 5 28 3))
        (.op (.sub 5 5 7)))))))

private theorem readAfter_eval (zero : m 2 = 0) (one : m 3 = 1) (ptr : m 21 = ↑(a+2 : Nat))
    (snd : m (a+1) = -(J.val : Int)) (field : m 4 = (mask F).val)
    (action : m 24 = (mask (D.D u)).val) (radix : m 28 = ↑(2^n : Nat))
    (lo : 80 ≤ a) (last : Addr H W (a+2)) (bits : 2*n+7 ≤ W) :
    ∃ t, Eval H W readAfter m t 7 ∧ t 7 = J.val ∧ t 23 = (mask F).val ∧
      t 4 = (mask (D.D u)).val ∧ t 5 = (complement J).val ∧
      (∀ j, j ≠ 4 → j ≠ 5 → j ≠ 7 → j ≠ 11 → j ≠ 23 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 28) := last.down (j:=j) (by omega)
  have fit (x : Nat) (hx : x ≤ 2^n) : Data W (x : Int) := ShiftK.fit (by omega) hx
  have fitJ := fit J.val (Nat.le_of_lt J.isLt)
  have neg : Data W (-(J.val : Int)) := by simpa [Data] using fitJ
  let s₁ := write m 11 (a+1 : Nat)
  let s₂ := write s₁ 7 (-(J.val : Int))
  let s₃ := write s₂ 7 J.val
  let s₄ := write s₃ 23 (mask F).val
  let s₅ := write s₄ 4 (mask (D.D u)).val
  let s₆ := write s₅ 5 (2^n-1 : Nat)
  have z := reg 2 (by decide)
  have inc := reg 3 (by decide)
  have r₄ := reg 4 (by decide)
  have r₅ := reg 5 (by decide)
  have r₇ := reg 7 (by decide)
  have r₁₁ := reg 11 (by decide)
  have next := last.down (j:=a+1) (by omega)
  have e₁ := Eval.binary .sub (m:=m) r₁₁ (reg 21 (by decide)) inc next.data
    (by simp [Bin.apply,ptr,one]; omega)
  have e₂ := Eval.load (m:=s₁) r₇ r₁₁ next neg (write_same ..)
    (by simp [s₁,write,show a+1 ≠ 11 by omega,snd])
  have e₃ := Eval.binary .sub (m:=s₂) r₇ z r₇ fitJ (by simp [s₂,s₁,write,zero,Bin.apply])
  have e₄ := Eval.binary .add (m:=s₃) (reg 23 (by decide)) r₄ z
    (fit _ (Nat.le_of_lt (mask F).isLt)) (by simp [s₃,s₂,s₁,write,zero,field,Bin.apply])
  have e₅ := Eval.binary .add (m:=s₄) r₄ (reg 24 (by decide)) z
    (fit _ (Nat.le_of_lt (mask (D.D u)).isLt)) (by simp [s₄,s₃,s₂,s₁,write,zero,action,Bin.apply])
  have e₆ := Eval.binary .sub (m:=s₅) r₅ (reg 28 (by decide)) inc (fit (2^n-1) (Nat.sub_le ..))
    (by simp [s₅,s₄,s₃,s₂,s₁,write,one,radix,Bin.apply,Int.natCast_sub (Nat.two_pow_pos n)])
  have e₇ := Eval.binary .sub (m:=s₆) r₅ r₅ r₇ (fit _ (Nat.le_of_lt (complement J).isLt))
    (by simp [s₆,s₅,s₄,s₃,write,Bin.apply,AxisK.complement_val]; have := J.isLt; omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq e₇))))),?_,?_,?_,write_same ..,?_⟩
  · simp [s₆,s₅,s₄,s₃,write]
  · simp [s₆,s₅,s₄,write]
  · simp [s₆,s₅,write]
  · intro j j₄ j₅ j₇ j₁₁ j₂₃
    simp [s₆,s₅,s₄,s₃,s₂,s₁,write,j₄,j₅,j₇,j₁₁,j₂₃]

def read : Cmd :=
  .seq CellSumK.decode (.seq readAfter (.seq reconstruct (.op (.add 4 23 2))))

def safe (j : Nat) := (j < 5 ∨ 7 < j) ∧ (j < 11 ∨ 23 < j) ∧ j ≠ 26

theorem read_eval (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (field : m 4 = (mask F).val) (ptr : m 21 = a) (action : m 24 = (mask (D.D u)).val)
    (fst : m a = (T.val : Int)+1) (snd : m (a+1) = -(J.val : Int))
    (radix : m 28 = ↑(2^n : Nat)) (valid : Valid T J) (lo : 80 ≤ a)
    (last : Addr H W (a+2)) (bits : 2*n+7 ≤ W) :
    ∃ t, Eval H W read m t (45*n+34) ∧ t 21 = ↑(a+2 : Nat) ∧ t 22 = T.val ∧
      t 6 = (donor D u (T,J)).val ∧ t 7 = J.val ∧
      t 26 = ↑(T.val * 2^n + (J.val &&& (mask F).val) : Nat) ∧
      (∀ j, safe j → t j = m j) := by
  obtain ⟨s,ev,next,target,_,packed,keep⟩ := CellSumK.decode_eval dim zero one two field ptr
    fst snd radix lo last bits
  have clean (j : Nat) (hj : safe j) : s j = m j := by
    unfold safe at hj
    exact keep j (by omega) (by omega) (by omega) (by omega)
  obtain ⟨v,load,right,saveField,act,out,save⟩ := readAfter_eval
    ((clean 2 (by unfold safe; omega)).trans zero) ((clean 3 (by unfold safe; omega)).trans one)
    next ((clean (a+1) (by unfold safe; omega)).trans snd)
    ((clean 4 (by unfold safe; omega)).trans field) ((clean 24 (by unfold safe; omega)).trans action)
    ((clean 28 (by unfold safe; omega)).trans radix) lo last bits
  have stable (j : Nat) (hj : safe j) (ne : j ≠ 4) : v j = m j := by
    apply Eq.trans _ (clean j hj)
    unfold safe at hj
    exact save j ne (by omega) (by omega) (by omega) (by omega)
  have low (j : Nat) (hj : j < 4 ∨ j = 10) := stable j (by unfold safe; omega) (by omega)
  have big (j : Nat) (hj : j = 21 ∨ j = 22 ∨ j = 26) :=
    save j (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨t,run,found,frame⟩ := reconstruct_eval ((low 0 (by decide)).trans dim)
    ((low 2 (by decide)).trans zero) ((low 3 (by decide)).trans one) ((low 10 (by decide)).trans two)
    act out ((big 22 (by decide)).trans target) right valid bits (last.down (by omega))
  have final := Eval.binary .add (m:=t) (last.down (j:=4) (by omega)) (last.down (j:=23) (by omega))
    (last.down (j:=2) (by omega)) (ShiftK.fit (by omega) (Nat.le_of_lt (mask F).isLt))
    (by simp only [Bin.apply,frame 23 (by decide) (by decide),saveField,frame 2 (by decide) (by decide),
      low 2 (by decide),zero,Int.add_zero])
  have endEq (j : Nat) (hj : j < 4 ∨ 6 < j) (away : j < 11 ∨ 20 < j) :
      write t 4 (mask F).val j = v j :=
    (write_other (by omega) _ _).trans (frame j hj away)
  rw [show 45*n+34 = 15*n+13+(7+((30*n+13)+1)) by omega]
  refine ⟨_,ev.seq (load.seq (run.seq final)),(endEq 21 (by decide) (by decide)).trans
    ((big _ (by decide)).trans next),(endEq 22 (by decide) (by decide)).trans
    ((big _ (by decide)).trans target),(write_other (by decide : 6 ≠ 4) _ _).trans found,
    (endEq 7 (by decide) (by decide)).trans right,(endEq 26 (by decide) (by decide)).trans
    ((big _ (by decide)).trans packed),?_⟩
  intro j hj
  by_cases eq : j = 4
  · subst j; exact (write_same ..).trans field.symm
  · apply Eq.trans _ (stable j hj eq)
    unfold safe at hj
    exact endEq j (by omega) (by omega)

end MSSC.RAM.Flow.MomentK
