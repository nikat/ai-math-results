import MSSC.BankCore

/-! Enter the job sweep. The two persistent words immediately below
the bank spill area hold the remaining jobs and the directory cursor. -/
namespace MSSC.RAM.Flow.SweepK

variable {d x r H W : Nat} {m : Mem}

def enter : Cmd :=
  .seq (.op (.sub 11 49 3))
  (.seq (.op (.load 12 11))
  (.seq (.op (.sub 13 11 3))
  (.seq (.op (.load 13 13))
  (.seq (.op (.literal 14 8))
  (.seq (.op (.sub 14 12 14))
  (.seq (.op (.store 14 13))
  (.seq (.op (.sub 14 14 3))
  (.seq (.op (.store 14 49)) (.op (.load 49 11))))))))))

theorem enter_eval (ptr : m 49 = d) (base : m (d-1) = x) (rem : m (d-2) = r)
    (one : m 3 = 1) (lo : 100 ≤ d) (sep : d < x-9) (last : Addr H W x)
    (fits : Data W (r : Int)) :
    ∃ t, Eval H W enter m t 10 ∧ t 49 = x ∧ t (x-8) = r ∧ t (x-9) = d ∧
      ∀ j, (j < 11 ∨ 19 < j) → j ≠ 49 → j < x-9 → t j = m j := by
  have reg (j : Nat) (hj : j ≤ 49) : Addr H W j := last.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₁₁ := reg 11 (by decide)
  have r₁₂ := reg 12 (by decide)
  have r₁₃ := reg 13 (by decide)
  have r₁₄ := reg 14 (by decide)
  have r₄₉ := reg 49 (by decide)
  have d₁ := last.down (j:=d-1) (by omega)
  have d₂ := last.down (j:=d-2) (by omega)
  have x₈ := last.down (j:=x-8) (by omega)
  have x₉ := last.down (j:=x-9) (by omega)
  let a := write m 11 (d-1 : Nat)
  let b := write a 12 x
  let c := write b 13 (d-2 : Nat)
  let u := write c 13 r
  let v := write u 14 8
  let w := write v 14 (x-8 : Nat)
  let z := write w (x-8) r
  let s := write z 14 (x-9 : Nat)
  let q := write s (x-9) d
  have e₁ := Eval.binary .sub (m:=m) r₁₁ r₄₉ r₃ d₁.data
    (by simp [Bin.apply,ptr,one] <;> omega)
  have e₂ := Eval.load (m:=a) r₁₂ r₁₁ d₁ last.data (write_same ..)
    (by simp [a,write,show d-1 ≠ 11 by omega,base])
  have e₃ := Eval.binary .sub (m:=b) r₁₃ r₁₁ r₃ d₂.data
    (by simp [Bin.apply,b,a,write,one] <;> omega)
  have e₄ := Eval.load (m:=c) r₁₃ r₁₃ d₂ fits (write_same ..) (by
    simp [c,b,a,write,show d-2 ≠ 13 by omega,show d-2 ≠ 12 by omega,
      show d-2 ≠ 11 by omega,rem])
  have e₅ : Eval H W (.op (.literal 14 8)) u v 1 :=
    .op (.literal r₁₄ (reg 8 (by decide)).data)
  have e₆ := Eval.binary .sub (m:=v) r₁₄ r₁₂ r₁₄ x₈.data
    (by simp [Bin.apply,v,u,c,b,write] <;> omega)
  have e₇ := Eval.store (m:=w) r₁₄ r₁₃ x₈ fits (write_same ..) (by simp [w,v,u,write])
  have e₈ := Eval.binary .sub (m:=z) r₁₄ r₁₄ r₃ x₉.data (by
    simp [Bin.apply,z,w,v,u,c,b,a,write,show 14 ≠ x-8 by omega,show 3 ≠ x-8 by omega,one]
    <;> omega)
  have same (j : Nat) (hj : j < 12 ∨ 14 < j) (small : j < x-9) : s j = a j := by
    simp [s,z,w,v,u,c,b,write,show j ≠ 12 by omega,show j ≠ 13 by omega,
      show j ≠ 14 by omega,show j ≠ x-8 by omega]
  have e₉ := Eval.store (m:=s) r₁₄ r₄₉ x₉ (last.down (j:=d) (by omega)).data
    (write_same ..) (by rw [same 49 (by decide) (by omega)]; simp [a,write,ptr])
  have keep (j : Nat) (hj : j < 12 ∨ 14 < j) (small : j < x-9) : q j = a j :=
    (write_other (by omega : j ≠ x-9) _ _).trans (same j hj small)
  have e₁₀ := Eval.load (m:=q) r₄₉ r₁₁ d₁ last.data
    ((keep 11 (by decide) (by omega)).trans (write_same ..))
    ((keep (d-1) (by omega) (by omega)).trans (by simp [a,write,show d-1 ≠ 11 by omega,base]))
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq (e₉.seq e₁₀)))))))),
    write_same ..,?_,?_,?_⟩
  · simp [q,s,z,write,show x-8 ≠ 49 by omega,show x-8 ≠ x-9 by omega,show x-8 ≠ 14 by omega]
  · exact (write_other (by omega : x-9 ≠ 49) _ _).trans (write_same ..)
  · intro j hj ne small
    exact (write_other ne _ _).trans ((keep j (by omega) small).trans
      (write_other (by omega : j ≠ 11) _ _))

end MSSC.RAM.Flow.SweepK
