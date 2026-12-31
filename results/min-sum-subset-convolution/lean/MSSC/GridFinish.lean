import MSSC.GridRead

/-! Read the request tape base, its length and the tensor power
immediately after the two grid descriptions. -/
namespace MSSC.RAM.Flow.GridK

variable {H W h a l r : Nat} {m : Mem}

def finish : Cmd :=
  .seq (.op (.load 24 22))
  (.seq (.op (.add 22 22 3))
  (.seq (.op (.load 25 22))
  (.seq (.op (.add 22 22 3)) (.op (.load 29 22)))))

theorem finish_eval (ptr : m 22 = h) (one : m 3 = 1)
    (tape : QuotaK.Tape m h [a,l,r]) (lo : 80 ≤ h) (last : Addr H W (h+3))
    (fa : Data W (a : Int)) (fl : Data W (l : Int)) (fr : Data W (r : Int)) :
    ∃ t, Eval H W finish m t 5 ∧ t 24 = a ∧ t 25 = l ∧ t 29 = r ∧
      (∀ j, j ≠ 22 → j ≠ 24 → j ≠ 25 → j ≠ 29 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 29) := last.down (j:=j) (by omega)
  have cur := reg 22 (by decide)
  have unit := reg 3 (by decide)
  have next := last.down (j:=h+1) (by omega)
  have endAt := last.down (j:=h+2) (by omega)
  let u₁ := write m 24 a
  let u₂ := write u₁ 22 (h+1 : Nat)
  let u₃ := write u₂ 25 l
  let u₄ := write u₃ 22 (h+2 : Nat)
  have e₁ := Eval.load (reg 24 (by decide)) cur (last.down (by omega)) fa ptr tape.1
  have e₂ := Eval.binary .add (m:=u₁) cur cur unit next.data
    (by simp [Bin.apply,u₁,write,ptr,one])
  have e₃ := Eval.load (m:=u₂) (reg 25 (by decide)) cur next fl (write_same ..)
    (by simp [u₂,u₁,write,show h+1 ≠ 22 by omega,show h+1 ≠ 24 by omega,tape.2.1])
  have e₄ := Eval.binary .add (m:=u₃) cur cur unit endAt.data
    (by simp [Bin.apply,u₃,u₂,u₁,write,one]; omega)
  have e₅ := Eval.load (m:=u₄) (reg 29 (by decide)) cur endAt fr (write_same ..)
    (by simp [u₄,u₃,u₂,u₁,write,show h+2 ≠ 22 by omega,show h+2 ≠ 24 by omega,
      show h+2 ≠ 25 by omega]; exact tape.2.2.1)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_,write_same ..,?_⟩
  · simp [u₄,u₃,u₂,u₁,write]
  · simp [u₄,u₃,write]
  · intro j a b c d
    simp [u₄,u₃,u₂,u₁,write,a,b,c,d]

end MSSC.RAM.Flow.GridK
