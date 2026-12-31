import MSSC.WalkTernary
import MSSC.FlowStep
import MSSC.KronWidth

/-! One ternary digit gives the two bits for the next mask positions.
For a digit d in {0,1,2}, the indicators of d = 0 and d = 1 are
respectively (3-d)/3 and d*(2-d). This needs no conditional jumps. -/
namespace MSSC.RAM.Flow.Walk
variable {n H W t : Nat} {m : Mem}

theorem tritFlag_le (t j : Nat) : tritFlag t j ≤ 1 := by
  unfold tritFlag
  split <;> decide

private theorem tritFlag_zero (t : Nat) :
    ((3-(t%3) : Nat) : Int) / 3 = (tritFlag t 0 : Int) := by
  unfold tritFlag
  split <;> omega

private theorem tritFlag_one (t : Nat) :
    ((t%3 : Nat) : Int) * ((2-(t%3) : Nat) : Int) = (tritFlag t 1 : Int) := by
  unfold tritFlag
  have cases : t%3 = 0 ∨ t%3 = 1 ∨ t%3 = 2 := by omega
  rcases cases with h|h|h <;> rw [h] <;> decide

theorem data_trits (bits : 2*n+14 ≤ W) {v : Nat} (bound : v ≤ 3^n) :
    Data W (v : Int) := by
  apply Nat.le_trans (Kron.width_of_pow (m:=2*n) _) (show 2*n+2 ≤ W by omega)
  rw [Int.natAbs_natCast,Nat.pow_mul]
  exact Nat.le_trans bound (Nat.pow_le_pow_left (by decide) n)

theorem data_mask (bits : 2*n+14 ≤ W) {v : Nat} (bound : v ≤ 2^n) :
    Data W (v : Int) :=
  data_trits bits (Nat.le_trans bound (Nat.pow_le_pow_left (by decide) n))

theorem data_literal (reg : Addr H W 23) (v : Nat) (bound : v ≤ 23) :
    Data W (v : Int) := (reg.down bound).data

/-- Input 16 is replaced by its quotient on division by three.
The indicators are written to 21 and 22. -/
def takeDigit : Cmd :=
  .seq (.op (.div 19 16 18))
  (.seq (.op (.mul 20 19 18))
  (.seq (.op (.sub 20 16 20))
  (.seq (.op (.add 16 19 2))
  (.seq (.op (.sub 21 18 20))
  (.seq (.op (.sub 22 21 3))
  (.seq (.op (.mul 22 20 22))
        (.op (.div 21 21 18))))))))

theorem takeDigit_eval (reg : Addr H W 23) (bits : 2*n+14 ≤ W)
    (z : m 2 = 0) (o : m 3 = 1) (three : m 18 = 3) (num : m 16 = t) (small : t < 3^n) :
    ∃ u, Eval H W takeDigit m u 8 ∧ u 16 = ↑(t/3 : Nat) ∧
      u 21 = ↑(tritFlag t 0) ∧ u 22 = ↑(tritFlag t 1) ∧
      ∀ j, j ≠ 16 → (j < 19 ∨ 22 < j) → u j = m j := by
  have a₂ : Addr H W 2 := reg.down (by decide)
  have a₃ : Addr H W 3 := reg.down (by decide)
  have a₁₆ : Addr H W 16 := reg.down (by decide)
  have a₁₈ : Addr H W 18 := reg.down (by decide)
  have a₁₉ : Addr H W 19 := reg.down (by decide)
  have a₂₀ : Addr H W 20 := reg.down (by decide)
  have a₂₁ : Addr H W 21 := reg.down (by decide)
  have a₂₂ : Addr H W 22 := reg.down (by decide)
  have div : Data W ((t/3 : Nat) : Int) := data_trits bits (by omega)
  have mul : Data W ((t/3*3 : Nat) : Int) := data_trits bits (by omega)
  have first := Eval.binary .div (m:=m) a₁₉ a₁₆ a₁₈ div (by
    rw [Bin.apply,num,three,Int.natCast_ediv]; rfl)
  let m₁ := write m 19 (↑(t/3 : Nat))
  have second := Eval.binary .mul (m:=m₁) a₂₀ a₁₉ a₁₈ mul (by
    simp [Bin.apply,m₁,write,three])
  let m₂ := write m₁ 20 (↑(t/3*3 : Nat))
  have third := Eval.binary .sub (m:=m₂) a₂₀ a₁₆ a₂₀ (data_literal reg (t%3) (by omega)) (by
    simp [Bin.apply,m₂,m₁,write,num]
    omega)
  let m₃ := write m₂ 20 (↑(t%3 : Nat))
  have fourth := Eval.binary .add (m:=m₃) a₁₆ a₁₉ a₂ div (by
    simp [Bin.apply,m₃,m₂,m₁,write,z])
  let m₄ := write m₃ 16 (↑(t/3 : Nat))
  have fifth := Eval.binary .sub (m:=m₄) a₂₁ a₁₈ a₂₀
    (data_literal reg (3-t%3) (by omega)) (by
      simp [Bin.apply,m₄,m₃,m₂,m₁,write,three] <;> omega)
  let m₅ := write m₄ 21 (↑(3-t%3 : Nat))
  have sixth := Eval.binary .sub (m:=m₅) a₂₂ a₂₁ a₃
    (data_literal reg (2-t%3) (by omega)) (by
      simp [Bin.apply,m₅,m₄,m₃,m₂,m₁,write,o] <;> omega)
  let m₆ := write m₅ 22 (↑(2-t%3 : Nat))
  have seventh := Eval.binary .mul (m:=m₆) a₂₂ a₂₀ a₂₂
    (data_literal reg (tritFlag t 1) (Nat.le_trans (tritFlag_le _ _) (by decide))) (by
      rw [Bin.apply,← tritFlag_one]
      simp [m₆,m₅,m₄,m₃,write])
  let m₇ := write m₆ 22 (↑(tritFlag t 1))
  have eighth := Eval.binary .div (m:=m₇) a₂₁ a₂₁ a₁₈
    (data_literal reg (tritFlag t 0) (Nat.le_trans (tritFlag_le _ _) (by decide))) (by
      rw [Bin.apply,← tritFlag_zero]
      simp [m₇,m₆,m₅,m₄,m₃,m₂,m₁,write,three])
  refine ⟨_,first.seq (second.seq (third.seq (fourth.seq (fifth.seq
    (sixth.seq (seventh.seq eighth)))))),?_,?_,?_,?_⟩
  · simp [m₇,m₆,m₅,m₄,write]
  · simp
  · simp [m₇,write]
  · intro j ne out
    simp [m₇,m₆,m₅,m₄,m₃,m₂,m₁,write,ne,show j ≠ 19 by omega,show j ≠ 20 by omega,
      show j ≠ 21 by omega,show j ≠ 22 by omega]

end MSSC.RAM.Flow.Walk
