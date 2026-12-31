import MSSC.CellSumTags
import MSSC.ShapeAnd

/-! Read one signed pair and form a radix key from the target and the
restricted right operand. Both components remain available separately. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering

variable {n H W a : Nat} {m : Mem} {F : Fin n → Bool} {T J : Index n}

private def readPair : Cmd :=
  .seq (.op (.load 22 21))
  (.seq (.op (.sub 22 22 3))
  (.seq (.op (.add 21 21 3))
  (.seq (.op (.load 5 21))
  (.seq (.op (.sub 5 2 5))
        (.op (.add 21 21 3))))))

private theorem readPair_eval (zero : m 2 = 0) (one : m 3 = 1) (ptr : m 21 = a)
    (fst : m a = (T.val : Int)+1) (snd : m (a+1) = -(J.val : Int)) (lo : 80 ≤ a)
    (last : Addr H W (a+2)) (bits : 2*n+7 ≤ W) :
    ∃ t, Eval H W readPair m t 6 ∧ t 21 = ↑(a+2 : Nat) ∧ t 22 = T.val ∧ t 5 = J.val ∧
      (∀ j, j ≠ 5 → j ≠ 21 → j ≠ 22 → t j = m j) := by
  have inc := last.down (j:=3) (by omega)
  have right := last.down (j:=5) (by omega)
  have cursor := last.down (j:=21) (by omega)
  have left := last.down (j:=22) (by omega)
  have next := last.down (j:=a+1) (by omega)
  have fit (x : Int) (le : x.natAbs ≤ 2^n) : Data W x :=
    Nat.le_trans (Kron.width_of_pow le) (by omega)
  have ht : T.val < 2^n := T.isLt
  have hj : J.val < 2^n := J.isLt
  let u := write m 22 ((T.val : Int)+1)
  let v := write u 22 T.val
  let w := write v 21 (a+1 : Nat)
  let x := write w 5 (-(J.val : Int))
  let y := write x 5 J.val
  have e₁ := Eval.load left cursor (last.down (by omega))
    (fit ((T.val : Int)+1) (by omega)) ptr fst
  have e₂ := Eval.binary .sub (m:=u) left left inc (fit (T.val : Int) (by omega))
    (by simp [Bin.apply,u,write,one])
  have e₃ := Eval.binary .add (m:=v) cursor cursor inc next.data
    (by simp [Bin.apply,v,u,write,ptr,one])
  have e₄ := Eval.load (m:=w) right cursor next (fit (-(J.val : Int)) (by omega))
    (write_same ..) (by simp [w,v,u,write,show a+1 ≠ 21 by omega,show a+1 ≠ 22 by omega,snd])
  have e₅ := Eval.binary .sub (m:=x) right (last.down (j:=2) (by omega)) right
    (fit (J.val : Int) (by omega)) (by simp [Bin.apply,x,w,v,u,write,zero])
  have e₆ := Eval.binary .add (m:=y) cursor cursor inc last.data
    (by simp [Bin.apply,y,x,w,v,u,write,one] <;> omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),write_same ..,?_,?_,?_⟩
  · simp [y,x,w,v,write]
  · simp [y,write]
  · intro j h₅ h₂₁ h₂₂
    simp [y,x,w,v,u,write,h₅,h₂₁,h₂₂]

private def packPair : Cmd :=
  .seq (.op (.add 23 6 2))
  (.seq (.op (.mul 26 22 28))
        (.op (.add 26 26 6)))

private theorem packPair_eval {K : Nat} (zero : m 2 = 0) (right : m 6 = K)
    (left : m 22 = T.val) (radix : m 28 = ↑(2^n : Nat)) (small : K < 2^n)
    (bits : 2*n+7 ≤ W) (regs : Addr H W 79) :
    ∃ t, Eval H W packPair m t 3 ∧ t 23 = K ∧ t 26 = ↑(T.val * 2^n + K : Nat) ∧
      (∀ j, j ≠ 23 → j ≠ 26 → t j = m j) := by
  have bound : T.val * 2^n + K ≤ 2^(2*n) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt small) _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ T.isLt)
  have fit (v : Nat) (le : v ≤ 2^(2*n)) : Data W (v : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=2*n) (by simpa using le)) (by omega)
  have low := regs.down (j:=6) (by decide)
  have dst := regs.down (j:=26) (by decide)
  let x := write m 23 K
  let y := write x 26 (T.val * 2^n : Nat)
  have e₁ := Eval.binary .add (m:=m) (regs.down (j:=23) (by decide)) low
    (regs.down (j:=2) (by decide)) (fit K (by omega)) (by simp [Bin.apply,right,zero])
  have e₂ := Eval.binary .mul (m:=x) dst (regs.down (j:=22) (by decide))
    (regs.down (j:=28) (by decide)) (fit (T.val * 2^n) (by omega))
    (by simp [Bin.apply,x,write,left,radix])
  have e₃ := Eval.binary .add (m:=y) dst dst low (fit _ bound)
    (by simp [Bin.apply,y,x,write,right])
  refine ⟨_,e₁.seq (e₂.seq e₃),?_,write_same ..,?_⟩
  · simp [y,x,write]
  · intro j h₂₃ h₂₆
    simp [y,x,write,h₂₃,h₂₆]

def decode : Cmd := .seq readPair (.seq ShapeK.land packPair)

theorem decode_eval (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (field : m 4 = (mask F).val) (ptr : m 21 = a)
    (fst : m a = (T.val : Int)+1) (snd : m (a+1) = -(J.val : Int))
    (radix : m 28 = ↑(2^n : Nat)) (lo : 80 ≤ a)
    (last : Addr H W (a+2)) (bits : 2*n+7 ≤ W) :
    ∃ t, Eval H W decode m t (15*n+13) ∧ t 21 = ↑(a+2 : Nat) ∧ t 22 = T.val ∧
      t 23 = ↑(J.val &&& (mask F).val : Nat) ∧
      t 26 = ↑(T.val * 2^n + (J.val &&& (mask F).val) : Nat) ∧
      (∀ j, j ≠ 5 → j ≠ 6 → j < 11 ∨ 23 < j → j ≠ 26 → t j = m j) := by
  have regs := last.down (j:=79) (by omega)
  obtain ⟨u,e₁,next,left,right,save⟩ := readPair_eval zero one ptr fst snd lo last bits
  have same (j : Nat) (hj : j ≤ 4 ∨ j = 10 ∨ j = 28) := save j (by omega) (by omega) (by omega)
  obtain ⟨v,e₂,val,keep⟩ := ShapeK.land_eval ((same _ (by decide)).trans dim)
    ((same _ (by decide)).trans zero) ((same _ (by decide)).trans one)
    ((same _ (by decide)).trans two) ((same _ (by decide)).trans field)
    right (mask F).isLt J.isLt bits regs
  rw [Nat.and_comm] at val
  have pass (j : Nat) (hj : j = 2 ∨ j = 21 ∨ j = 22 ∨ j = 28) := keep j (by omega) (by omega)
  obtain ⟨t,e₃,r,k,fr⟩ := packPair_eval
    ((pass _ (by decide)).trans ((same _ (by decide)).trans zero)) val
    ((pass _ (by decide)).trans left)
    ((pass _ (by decide)).trans ((same _ (by decide)).trans radix))
    (Nat.and_lt_two_pow _ (mask F).isLt) bits regs
  have back (j : Nat) (hj : j = 21 ∨ j = 22) :=
    (fr j (by omega) (by omega)).trans (pass _ (by omega))
  rw [show 15*n+13 = 6+((15*n+4)+3) by omega]
  refine ⟨_,e₁.seq (e₂.seq e₃),(back _ (by decide)).trans next,
    (back _ (by decide)).trans left,r,k,?_⟩
  intro j h₅ h₆ free h₂₆
  exact (fr j (by omega) h₂₆).trans ((keep j h₆ (by omega)).trans
    (save j h₅ (by omega) (by omega)))

end MSSC.RAM.Flow.CellSumK
