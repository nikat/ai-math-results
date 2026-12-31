import MSSC.FlowStep
import MSSC.KronWidth

/-! A stable binary partition scans records of two cells each. The
positive flag selects the requested value of one binary digit. -/
namespace MSSC.RAM.Flow.OrderK

variable {a K w D v H W : Nat} {val : Int} {m : Mem}

private def digit : Cmd :=
  .seq (.op (.div 15 13 5))
  (.seq (.op (.div 16 15 4))
  (.seq (.op (.mul 16 16 4))
        (.op (.sub 15 15 16))))

private def test : Cmd :=
  .seq (.op (.sub 15 15 6))
  (.seq (.op (.mul 15 15 15))
        (.op (.sub 15 3 15)))

def read : Cmd :=
  .seq (.op (.load 13 10))
  (.seq (.op (.add 10 10 3))
  (.seq (.op (.load 14 10))
  (.seq (.op (.add 10 10 3))
  (.seq digit test))))

def readCost := 11

private theorem digit_eval (num : m 13 = K) (two : m 4 = 2) (divisor : m 5 = D)
    (pos : 0 < D) (reg : Addr H W 16) (bound : K ≤ 2^w) (bits : w+4 ≤ W) :
    ∃ t, Eval H W digit m t 4 ∧ t 15 = ↑(K/D%2 : Nat) ∧
      (∀ j, j ≠ 15 → j ≠ 16 → t j = m j) := by
  have r₁₅ := reg.down (j:=15) (by decide)
  have r₄ := reg.down (j:=4) (by decide)
  have fit (i : Nat) (le : i ≤ 2^w) : Data W (i : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=w) (by simpa using le)) (by omega)
  let q := K/D
  have le : q ≤ 2^w :=
    Nat.div_le_of_le_mul (Nat.le_trans bound (Nat.le_mul_of_pos_left _ pos))
  let b := write m 15 q
  let c := write b 16 (q/2 : Nat)
  let d := write c 16 (q/2*2 : Nat)
  have e₁ := Eval.binary .div (m:=m) r₁₅ (reg.down (j:=13) (by decide))
    (reg.down (j:=5) (by decide)) (fit q le)
    (by rw [Bin.apply,num,divisor,Int.natCast_ediv])
  have e₂ := Eval.binary .div (m:=b) reg r₁₅ r₄ (fit (q/2) (by omega))
    (by simp only [Bin.apply,b,write_same,write_other (by decide : 4 ≠ 15),two]
        rw [Int.natCast_ediv]; rfl)
  have e₃ := Eval.binary .mul (m:=c) reg reg r₄ (fit (q/2*2) (by omega))
    (by simp [Bin.apply,c,b,write,two])
  have e₄ := Eval.binary .sub (m:=d) r₁₅ r₁₅ reg (fit (q%2) (Nat.le_trans (Nat.mod_le ..) le))
    (by simp [Bin.apply,d,c,b,write]; omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),write_same ..,?_⟩
  intro j ne ne'
  simp [d,c,b,write,ne,ne']

private theorem test_eval {i : Nat} (num : m 15 = i) (want : m 6 = v) (one : m 3 = 1)
    (bit : i ≤ 1) (small : v ≤ 1) (reg : Addr H W 15) :
    ∃ t, Eval H W test m t 3 ∧ (0 < t 15 ↔ i = v) ∧ (∀ j, j ≠ 15 → t j = m j) := by
  let diff := (i : Int) - v
  have limits : diff = -1 ∨ diff = 0 ∨ diff = 1 := by unfold diff; omega
  have fit (x : Int) (le : x.natAbs ≤ 1) : Data W x := (reg.down (j:=x.natAbs) (by omega)).width
  have square : diff * diff = 0 ∨ diff * diff = 1 := by
    rcases limits with h | h | h <;> rw [h] <;> decide
  let b := write m 15 diff
  let c := write b 15 (diff*diff)
  have e₁ := Eval.binary .sub (m:=m) reg reg (reg.down (j:=6) (by decide))
    (fit diff (by omega)) (by rw [Bin.apply,num,want])
  have e₂ := Eval.binary .mul (m:=b) reg reg reg (fit (diff*diff) (by omega))
    (by simp [Bin.apply,b])
  have e₃ := Eval.binary .sub (m:=c) reg (reg.down (j:=3) (by decide)) reg
    (fit (1-diff*diff) (by omega)) (by simp [Bin.apply,c,b,write,one])
  refine ⟨_,e₁.seq (e₂.seq e₃),?_,?_⟩
  · rw [write_same]
    have eq : diff = 0 ↔ i = v := by unfold diff; omega
    rw [← eq]
    rcases limits with h | h | h <;> rw [h] <;> decide
  · intro j ne
    simp [c,b,write,ne]

theorem read_eval (ptr : m 10 = a) (keyIn : m a = K) (value : m (a+1) = val)
    (one : m 3 = 1) (two : m 4 = 2) (divisor : m 5 = D) (want : m 6 = v)
    (pos : 0 < D) (small : v ≤ 1) (lo : 80 ≤ a) (last : Addr H W (a+2))
    (bound : K ≤ 2^w) (payload : val.natAbs ≤ 2^w) (bits : w+4 ≤ W) :
    ∃ t, Eval H W read m t readCost ∧ t 10 = ↑(a+2 : Nat) ∧
      t 13 = K ∧ t 14 = val ∧ (0 < t 15 ↔ K/D%2 = v) ∧
      (∀ j, j ≠ 10 → j < 13 ∨ 19 < j → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 16) : Addr H W j := last.down (by omega)
  have r₁₀ := reg 10 (by decide)
  have r₃ := reg 3 (by decide)
  have next : Addr H W (a+1) := last.down (by omega)
  have keyFit : Data W (K : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=w) (by simpa using bound)) (by omega)
  have payFit : Data W val := Nat.le_trans (Kron.width_of_pow payload) (by omega)
  let b := write m 13 K
  let c := write b 10 (a+1 : Nat)
  let d := write c 14 val
  let e := write d 10 (a+2 : Nat)
  have e₁ := Eval.load (reg 13 (by decide)) r₁₀ (last.down (by omega)) keyFit ptr keyIn
  have e₂ := Eval.binary .add (m:=b) r₁₀ r₁₀ r₃ next.data (by simp [Bin.apply,b,write,ptr,one])
  have e₃ := Eval.load (m:=c) (reg 14 (by decide)) r₁₀ next payFit (write_same ..)
    (by simp [c,b,write,show a+1 ≠ 10 by omega,show a+1 ≠ 13 by omega,value])
  have e₄ := Eval.binary .add (m:=d) r₁₀ r₁₀ r₃ last.data
    (by simp [Bin.apply,d,c,b,write,one] <;> omega)
  have same (j : Nat) (hj : j ≠ 10) (hk : j < 13 ∨ 19 < j) : e j = m j := by
    simp [e,d,c,b,write,hj,show j ≠ 13 by omega,show j ≠ 14 by omega]
  have src : e 13 = K := by simp [e,d,c,b,write]
  obtain ⟨u,step,digit',keep⟩ := digit_eval src ((same 4 (by decide) (by decide)).trans two)
    ((same 5 (by decide) (by decide)).trans divisor) pos (reg 16 (by decide)) bound bits
  have saved (j : Nat) (hj : j < 10) : u j = m j :=
    (keep _ (by omega) (by omega)).trans (same _ (by omega) (by omega))
  obtain ⟨t,check,flag,save⟩ := test_eval digit' ((saved 6 (by decide)).trans want)
    ((saved 3 (by decide)).trans one) (by omega) small (reg 15 (by decide))
  have outside (j : Nat) (hj : j ≠ 15) (hk : j ≠ 16) : t j = e j :=
    (save _ hj).trans (keep _ hj hk)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (step.seq check)))),
    (outside 10 (by decide) (by decide)).trans (write_same ..),
    (outside 13 (by decide) (by decide)).trans src,?_,flag,?_⟩
  · rw [outside 14 (by decide) (by decide)]
    simp [e,d,write]
  · intro j ne hj
    exact (outside _ (by omega) (by omega)).trans (same _ ne hj)

end MSSC.RAM.Flow.OrderK
