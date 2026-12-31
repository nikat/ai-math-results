import MSSC.ShapeAnd

/-! Extend a list of masks by translating each entry by one basis
vector. Intersection is computed once, then removed from both masks
before adding the two disjoint remainders. -/
namespace MSSC.RAM.Flow.ShiftK

variable {n H W w v a b K : Nat} {m : Mem}

private theorem digit_step (x i : Nat) :
    x % 2^(i+1) = x % 2^i + 2^i * (x.testBit i).toNat := by
  rw [Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2^i) with e|e <;> simp [e]

theorem xor_sum (hv : v < 2^n) (hw : w < 2^n) :
    (v ^^^ w) + 2*(v &&& w) = v+w := by
  have aux (i : Nat) : (v ^^^ w) % 2^i + 2*((v &&& w) % 2^i) = v % 2^i + w % 2^i := by
    induction i with
    | zero => simp [Nat.mod_one]
    | succ i ih =>
      simp only [digit_step _ i,Nat.testBit_xor,Nat.testBit_and]
      cases v.testBit i <;> cases w.testBit i <;>
        simp <;> omega
  simpa only [Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hw,
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hv hw),Nat.mod_eq_of_lt (Nat.and_lt_two_pow v hw)]
    using aux n

private def combine : Cmd :=
  .seq (.op (.sub 11 4 6))
  (.seq (.op (.sub 12 5 6))
        (.op (.add 6 11 12)))

private theorem combine_eval (left : m 4 = v) (right : m 5 = w) (inter : m 6 = ↑(v &&& w : Nat))
    (hv : v < 2^n) (hw : w < 2^n) (bits : 2*n+7 ≤ W) (regs : Addr H W 79) :
    ∃ t, Eval H W combine m t 3 ∧ t 6 = ↑(v ^^^ w : Nat) ∧
      (∀ j, j ≠ 6 → j ≠ 11 → j ≠ 12 → t j = m j) := by
  have fit (z : Nat) (hz : z < 2^n) : Data W (z : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=n) (by simpa using Nat.le_of_lt hz)) (by omega)
  have r₆ := regs.down (j:=6) (by decide)
  have r₁₁ := regs.down (j:=11) (by decide)
  have r₁₂ := regs.down (j:=12) (by decide)
  have l : (v &&& w) ≤ v := Nat.and_le_left
  have r : (v &&& w) ≤ w := Nat.and_le_right
  let s := write m 11 (v-(v &&& w) : Nat)
  let t := write s 12 (w-(v &&& w) : Nat)
  have e₁ := Eval.binary .sub (m:=m) r₁₁ (regs.down (j:=4) (by decide)) r₆
    (fit (v-(v &&& w)) (by omega)) (by simp [Bin.apply,left,inter] <;> omega)
  have e₂ := Eval.binary .sub (m:=s) r₁₂ (regs.down (j:=5) (by decide)) r₆
    (fit (w-(v &&& w)) (by omega)) (by simp [Bin.apply,s,write,right,inter] <;> omega)
  have e₃ := Eval.binary .add (m:=t) r₆ r₁₁ r₁₂ (fit _ (Nat.xor_lt_two_pow hv hw))
    (by simp [Bin.apply,t,s,write]; have eq := xor_sum hv hw; omega)
  refine ⟨_,e₁.seq (e₂.seq e₃),write_same ..,?_⟩
  intro j a b c
  simp [t,s,write,a,b,c]

def xorMasks : Cmd := .seq ShapeK.land combine

theorem xorMasks_eval (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (left : m 4 = v) (right : m 5 = w) (hv : v < 2^n) (hw : w < 2^n)
    (bits : 2*n+7 ≤ W) (regs : Addr H W 79) :
    ∃ t, Eval H W xorMasks m t (15*n+7) ∧ t 6 = ↑(v ^^^ w : Nat) ∧
      (∀ j, j ≠ 6 → (j < 11 ∨ 20 < j) → t j = m j) := by
  obtain ⟨s,ev,inter,keep⟩ := ShapeK.land_eval dim zero one two left right hv hw bits regs
  obtain ⟨t,run,out,save⟩ := combine_eval ((keep _ (by decide) (by decide)).trans left)
    ((keep _ (by decide) (by decide)).trans right) inter hv hw bits regs
  exact ⟨_,ev.seq run,out,
    fun j hj away => (save j hj (by omega) (by omega)).trans (keep j hj away)⟩

private def putMask : Cmd :=
  .seq (.op (.add 21 21 3))
  (.seq (.op (.sub 23 23 3))
  (.seq (.op (.store 22 6)) (.op (.add 22 22 3))))

private theorem putMask_eval (one : m 3 = 1) (val : m 6 = v)
    (src : m 21 = a) (dst : m 22 = b) (rem : m 23 = ↑(K+1 : Nat))
    (fit : Data W (v : Int)) (lo : 80 ≤ a) (sep : a < b)
    (far : Addr H W (b+1)) (ctr : Addr H W (K+1)) :
    ∃ t, Eval H W putMask m t 4 ∧ t 21 = ↑(a+1 : Nat) ∧ t 22 = ↑(b+1 : Nat) ∧ t 23 = K ∧
      t b = v ∧ (∀ j, (j < 21 ∨ 23 < j) → j ≠ b → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 23) : Addr H W j := far.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₂₁ := reg 21 (by decide)
  have r₂₂ := reg 22 (by decide)
  have r₂₃ := reg 23 (by decide)
  let u := write m 21 (a+1 : Nat)
  let s := write u 23 K
  let t := write s b v
  have e₁ := Eval.binary .add (m:=m) r₂₁ r₂₁ r₃ (far.down (j:=a+1) (by omega)).data
    (by simp [Bin.apply,src,one])
  have e₂ := Eval.binary .sub (m:=u) r₂₃ r₂₃ r₃ (ctr.down (j:=K) (by omega)).data
    (by simp [Bin.apply,u,write,rem,one])
  have e₃ := Eval.store (m:=s) r₂₂ (reg 6 (by decide)) (far.down (j:=b) (by omega)) fit
    (by simp [s,u,write,dst]) (by simp [s,u,write,val])
  have e₄ := Eval.binary .add (m:=t) r₂₂ r₂₂ r₃ far.data
    (by simp [Bin.apply,t,s,u,write,show 22 ≠ b by omega,show 3 ≠ b by omega,dst,one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),?_,write_same ..,?_,?_,?_⟩
  · simp [t,s,u,write,show 21 ≠ b by omega]
  · simp [t,s,write,show 23 ≠ b by omega]
  · simp [t,write,show b ≠ 22 by omega]
  · intro j hj away
    simp [t,s,u,write,away,show j ≠ 21 by omega,show j ≠ 22 by omega,show j ≠ 23 by omega]

def copyOne : Cmd := .seq (.op (.load 4 21)) (.seq xorMasks putMask)

theorem copyOne_eval (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (basis : m 5 = w) (src : m 21 = a) (dst : m 22 = b) (rem : m 23 = ↑(K+1 : Nat))
    (item : m a = v) (hw : w < 2^n) (hv : v < 2^n) (bits : 2*n+7 ≤ W)
    (lo : 80 ≤ a) (sep : a < b) (far : Addr H W (b+1)) (ctr : Addr H W (K+1)) :
    ∃ t, Eval H W copyOne m t (15*n+12) ∧ t 21 = ↑(a+1 : Nat) ∧ t 22 = ↑(b+1 : Nat) ∧
      t 23 = K ∧ t b = ↑(v ^^^ w : Nat) ∧
      (∀ j, j ≠ 4 → j ≠ 6 → (j < 11 ∨ 23 < j) → j ≠ b → t j = m j) := by
  have fit (z : Nat) (hz : z < 2^n) : Data W (z : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=n) (by simpa using Nat.le_of_lt hz)) (by omega)
  have regs := far.down (j:=79) (by omega)
  have read := Eval.load (regs.down (j:=4) (by decide)) (regs.down (by decide))
    (far.down (by omega)) (fit _ hv) src item
  have save (j : Nat) (hj : j ≠ 4) : write m 4 v j = m j := write_other hj _ _
  obtain ⟨s,ev,out,keep⟩ := xorMasks_eval ((save _ (by decide)).trans dim)
    ((save _ (by decide)).trans zero) ((save _ (by decide)).trans one)
    ((save _ (by decide)).trans two) (write_same ..) ((save _ (by decide)).trans basis)
    hv hw bits regs
  have same (j : Nat) (hj : j < 4 ∨ 20 < j) :=
    (keep j (by omega) (by omega)).trans (save j (by omega))
  obtain ⟨t,run,next,ptr,left,val,fr⟩ := putMask_eval ((same _ (by decide)).trans one)
    out ((same _ (by decide)).trans src) ((same _ (by decide)).trans dst)
    ((same _ (by decide)).trans rem) (fit _ (Nat.xor_lt_two_pow hv hw)) lo sep far ctr
  rw [show 15*n+12 = 1+(15*n+7+4) by omega]
  refine ⟨_,read.seq (ev.seq run),next,ptr,left,val,?_⟩
  intro j h₄ h₆ hj away
  exact (fr j (by omega) away).trans ((keep j h₆ (by omega)).trans (save j h₄))

end MSSC.RAM.Flow.ShiftK
