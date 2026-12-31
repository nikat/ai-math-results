import MSSC.FlowCurrent

/-! Set up the two consecutive array pairs for the scaling pass.
The copied inputs start at the base. Their scaled versions start
immediately after the inputs. -/
namespace MSSC.RAM.Flow.Scale
open Pack

/-- After the final iteration the destination points one cell beyond
the second scaled array. -/
theorem last_addr (n : Nat) {H W : Nat} (high : 256*2^n ≤ H) (bits : n+10 ≤ W) :
    Addr H W (base n+2*2^n+2*2^n) := by
  have limit : base n+2*2^n+2*2^n < 256*2^n := by
    have := Nat.two_pow_pos n
    unfold base
    omega
  have width : (base n+2*2^n+2*2^n).log2 < n+8 := by
    apply (Nat.log2_lt (by omega)).mpr
    rw [Nat.pow_add,Nat.mul_comm (2^n) (2^8),show 2^8 = 256 from rfl]
    exact limit
  exact ⟨Nat.le_trans limit high,by omega⟩

def pointers : Cmd :=
  .seq pointer
  (.seq (.op (.literal 4 64))
  (.seq (.op (.div 4 25 4))
  (.seq (.op (.add 5 25 3))
  (.seq (.op (.literal 3 1))
        (.op (.add 6 25 4))))))

theorem pointers_eval {n H W : Nat} {m : Mem} (sz : m 0 = n)
    (high : 256*2^n ≤ H) (bits : n+10 ≤ W) :
    ∃ t, Eval H W pointers m t (4*n+10) ∧ t 3 = 1 ∧ t 4 = ↑(2*2^n : Nat) ∧
      t 5 = ↑(base n) ∧ t 6 = ↑(base n+2*2^n : Nat) ∧
      (∀ j, j < 3 ∨ j = 8 ∨ j = 9 ∨ j = 11 ∨ j = 12 ∨ 64 ≤ j → t j = m j) := by
  have last := last_addr n high bits
  have room := base_room n
  have src : Addr H W (base n) := last.down (by omega)
  have dst : Addr H W (base n+2*2^n) := last.down (by omega)
  have len : Addr H W (2*2^n) := last.down (by omega)
  obtain ⟨s,ptr,z,_,addr,keep⟩ := pointer_eval sz src
  have r₃ : Addr H W 3 := src.down (by omega)
  have r₄ : Addr H W 4 := src.down (by omega)
  have r₅ : Addr H W 5 := src.down (by omega)
  have r₆ : Addr H W 6 := src.down (by omega)
  have r₂₅ : Addr H W 25 := src.down (by omega)
  let s₁ := write s 4 64
  let s₂ := write s₁ 4 ((2*2^n : Nat) : Int)
  let s₃ := write s₂ 5 (base n)
  let s₄ := write s₃ 3 1
  have e₁ : Eval H W (.op (.literal 4 64)) s s₁ 1 :=
    .op (.literal r₄ (src.down (j:=64) (by omega)).data)
  have e₂ := Eval.binary .div (m:=s₁) r₄ r₂₅ r₄ len.data (by
    simp [Bin.apply,s₁,write,addr,base]
    omega)
  have e₃ := Eval.binary .add (m:=s₂) r₅ r₂₅ r₃ src.data (by
    simp [Bin.apply,s₂,s₁,write,addr,z])
  have e₄ : Eval H W (.op (.literal 3 1)) s₃ s₄ 1 :=
    .op (.literal r₃ (src.down (j:=1) (by omega)).data)
  have e₅ := Eval.binary .add (m:=s₄) r₆ r₂₅ r₄ dst.data (by
    simp [Bin.apply,s₄,s₃,s₂,s₁,write,addr])
  refine ⟨_,ptr.seq (e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅)))),?_,?_,?_,write_same ..,?_⟩
  · simp [s₄,write]
  · simp [s₄,s₃,s₂,write]
  · simp [s₄,s₃,write]
  · intro j hj
    have h₃ : j ≠ 3 := by omega
    have h₄ : j ≠ 4 := by omega
    have h₅ : j ≠ 5 := by omega
    have h₆ : j ≠ 6 := by omega
    simp [s₄,s₃,s₂,s₁,write,h₃,h₄,h₅,h₆,keep j h₃ h₅ (by omega) (by omega)]

end MSSC.RAM.Flow.Scale
