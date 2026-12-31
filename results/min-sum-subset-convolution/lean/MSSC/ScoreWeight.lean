import MSSC.FlowStep

/-! Add one integer-weighted count to the accumulated score.
For an empty pool the effective denominator is one. -/
namespace MSSC.RAM.Flow.ScoreK

variable {H W D C N R : Nat} {m : Mem}

private theorem smaller {x y : Nat} (hy : Data W (y : Int)) (le : x ≤ y) :
    Data W (x : Int) := by
  have addr : Addr (y+1) W y := ⟨Nat.le_refl _,hy⟩
  exact (addr.down le).data

private def ratio : Cmd :=
  .branch 55 2 (.op (.div 11 63 55)) (.op (.mul 11 63 3))

def weight : Cmd :=
  .seq ratio (.seq (.op (.mul 12 27 11)) (.op (.add 54 54 12)))

theorem weight_eval (zero : m 2 = 0) (one : m 3 = 1) (den : m 63 = D) (cap : m 55 = C)
    (count : m 27 = N) (acc : m 54 = R) (regs : Addr H W 79)
    (dd : Data W (D : Int)) (total : Data W ↑(R+N*(D/max 1 C) : Nat)) :
    ∃ t l, l ≤ 5 ∧ Eval H W weight m t l ∧ t 54 = ↑(R+N*(D/max 1 C) : Nat) ∧
      (∀ j, (j < 11 ∨ 15 < j) → j ≠ 54 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 79) : Addr H W j := regs.down hj
  have fit := smaller dd (Nat.div_le_self D (max 1 C))
  let v := write m 11 (D/max 1 C : Nat)
  have first : ∃ l, l ≤ 3 ∧ Eval H W ratio m v l := by
    by_cases pos : 0 < C
    · have go := Eval.binary .div (m:=m) (reg 11 (by decide)) (reg 63 (by decide))
        (reg 55 (by decide)) fit (by rw [Bin.apply,den,cap,Int.natCast_ediv,show max 1 C = C by omega])
      exact ⟨_,Nat.le_refl _,.thenPos (reg 55 (by decide)) (by omega) go
        (reg 2 (by decide)) (by simp [write,zero])⟩
    · have go := Eval.binary .mul (m:=m) (reg 11 (by decide)) (reg 63 (by decide))
        (reg 3 (by decide)) fit (by simp [Bin.apply,den,one,show C = 0 by omega])
      exact ⟨2,by decide,.elseNonpos (reg 55 (by decide)) (by omega) go⟩
  obtain ⟨l,bound,ev⟩ := first
  let w := write v 12 (N*(D/max 1 C) : Nat)
  have prod := Eval.binary .mul (m:=v) (reg 12 (by decide)) (reg 27 (by decide))
    (reg 11 (by decide)) (smaller total (Nat.le_add_left ..))
    (by simp [Bin.apply,v,write,count])
  have sum := Eval.binary .add (m:=w) (reg 54 (by decide)) (reg 54 (by decide))
    (reg 12 (by decide)) total (by simp [Bin.apply,w,v,write,acc])
  refine ⟨_,_,by omega,ev.seq (prod.seq sum),write_same ..,?_⟩
  intro j hj ne
  simp [w,v,write,ne,show j ≠ 11 by omega,show j ≠ 12 by omega]

end MSSC.RAM.Flow.ScoreK
