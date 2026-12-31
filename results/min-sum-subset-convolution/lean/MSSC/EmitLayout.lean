import MSSC.EmitDeliver
import MSSC.EmitWrite

/-! For N raw records, the two sorting buffers and the stack occupy
the next 9N cells. Reports start immediately past the stack. -/
namespace MSSC.RAM.Flow.OrderK

variable {H W a N : Nat} {m : Mem} {expected : List Report}

def locate : Cmd :=
  .seq (.op (.add 37 30 30))
  (.seq (.op (.add 38 37 30))
  (.seq (.op (.add 29 28 38))
  (.seq (.op (.add 39 37 37))
  (.seq (.op (.add 31 29 39))
  (.seq (.op (.add 33 31 39))
        (.op (.add 34 33 30)))))))

abbrev locateSafe (j : Nat) :=
  j ≠ 29 ∧ j ≠ 31 ∧ j ≠ 33 ∧ j ≠ 34 ∧ j ≠ 37 ∧ j ≠ 38 ∧ j ≠ 39

theorem locate_eval (src : m 28 = a) (len : m 30 = N)
    (lo : 80 ≤ a) (last : Addr H W (a+12*N)) :
    ∃ t, Eval H W locate m t 7 ∧ t 29 = ↑(a+3*N : Nat) ∧ t 31 = ↑(a+7*N : Nat) ∧
      t 33 = ↑(a+11*N : Nat) ∧ t 34 = ↑(a+12*N : Nat) ∧
      (∀ j, locateSafe j → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 39) : Addr H W j := last.down (by omega)
  have fit (i : Nat) (hi : i ≤ a+12*N) : Data W (i : Int) := (last.down hi).data
  have r₂₉ := reg 29 (by decide)
  have r₃₀ := reg 30 (by decide)
  have r₃₁ := reg 31 (by decide)
  have r₃₃ := reg 33 (by decide)
  have r₃₇ := reg 37 (by decide)
  have r₃₈ := reg 38 (by decide)
  have r₃₉ := reg 39 (by decide)
  let u := write m 37 (2*N : Nat)
  let v := write u 38 (3*N : Nat)
  let w := write v 29 (a+3*N : Nat)
  let x := write w 39 (4*N : Nat)
  let y := write x 31 (a+7*N : Nat)
  let z := write y 33 (a+11*N : Nat)
  have e₁ := Eval.binary .add (m:=m) r₃₇ r₃₀ r₃₀ (fit (2*N) (by omega))
    (by simp [Bin.apply,len,Nat.two_mul])
  have e₂ := Eval.binary .add (m:=u) r₃₈ r₃₇ r₃₀ (fit (3*N) (by omega))
    (by simp [Bin.apply,u,write,len]; omega)
  have e₃ := Eval.binary .add (m:=v) r₂₉ (reg 28 (by decide)) r₃₈ (fit (a+3*N) (by omega))
    (by simp [Bin.apply,v,u,write,src])
  have e₄ := Eval.binary .add (m:=w) r₃₉ r₃₇ r₃₇ (fit (4*N) (by omega))
    (by simp [Bin.apply,w,v,u,write]; omega)
  have e₅ := Eval.binary .add (m:=x) r₃₁ r₂₉ r₃₉ (fit (a+7*N) (by omega))
    (by simp [Bin.apply,x,w,write]; omega)
  have e₆ := Eval.binary .add (m:=y) r₃₃ r₃₁ r₃₉ (fit (a+11*N) (by omega))
    (by simp [Bin.apply,y,x,write]; omega)
  have e₇ := Eval.binary .add (m:=z) (reg 34 (by decide)) r₃₃ r₃₀ last.data
    (by simp [Bin.apply,z,y,x,w,v,u,write,len]; omega)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq e₇))))),?_,?_,?_,write_same ..,?_⟩
  · simp [z,y,x,w,write]
  · simp [z,y,write]
  · simp [z,write]
  · intro j hj
    obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩ := hj
    simp [z,y,x,w,v,u,write,a₁,a₂,a₃,a₄,a₅,a₆,a₇]

theorem layout_linear (lo : 80 ≤ a) (last : Addr H W (a+12*N)) :
    Layout H W a (a+3*N) (a+7*N) N :=
  ⟨lo,last.down (by omega),
    ⟨by omega,by omega,last.down (by omega),last.down (by omega),.inl (by omega)⟩,
    .inl (by omega),.inl (by omega)⟩

theorem space_linear (lo : 80 ≤ a) (last : Addr H W (a+12*N)) :
    Space H W (a+3*N) (a+7*N) (a+11*N) N (writeWork (a+12*N) expected) := by
  refine ⟨by omega,last.down (by omega),?_⟩
  intro j hj
  unfold Away writeWork
  omega

end MSSC.RAM.Flow.OrderK
