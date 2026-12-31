import MSSC.FlowPair
import MSSC.KronWidth

/-!
The two low bits of a packed word indicate strict positivity. A zero
bit negates the corresponding magnitude, also covering zero. Each
branch takes two steps on either path.
-/
namespace MSSC.RAM.Flow.Pack

private def restoreSign (i : Nat) : Cmd :=
  .branch 19 3 .skip (.op (.sub i 3 i))

def signs : Cmd :=
  .seq (.op (.div 17 21 7))
  (.seq (.op (.div 19 17 7))
  (.seq (.op (.mul 19 19 7))
  (.seq (.op (.sub 19 17 19))
  (.seq (restoreSign 13)
  (.seq (.op (.mul 19 17 7))
  (.seq (.op (.sub 19 21 19))
        (restoreSign 15)))))))

private theorem restore_eval {m : Mem} {x : Int} {i H W : Nat}
    (zero : m 3 = 0) (mag : m i = x.natAbs) (test : 0 < m 19 ↔ 0 < x)
    (reg : Addr H W 19) (dst : Addr H W i) (data : Data W x) :
    Eval H W (restoreSign i) m (write m i x) 2 := by
  have r₃ : Addr H W 3 := reg.down (by decide)
  by_cases hx : 0 < x
  · have same : write m i x = m := by
      funext j
      by_cases e : j = i
      · subst j; rw [write_same]; omega
      · exact write_other e _ _
    rw [same]
    exact Eval.thenPos reg (test.mpr hx) (.skip _) r₃ (by omega)
  · have no : m 19 ≤ 0 := by omega
    exact Eval.elseNonpos reg no (Eval.binary .sub dst r₃ dst data (by
      simp only [Bin.apply,zero,mag]; omega))

private theorem first_sign (x y : Int) :
    0 < pair x y / 2 - pair x y / 2 / 2 * 2 ↔ 0 < x := by
  simp only [pair]
  split <;> split <;> omega

private theorem second_sign (x y : Int) :
    0 < pair x y - pair x y / 2 * 2 ↔ 0 < y := by
  simp only [pair]
  split <;> split <;> omega

theorem signs_eval {H W w : Nat} {x y : Int} {m : Mem}
    (zero : m 3 = 0) (two : m 7 = 2) (packed : m 21 = pair x y)
    (fx : m 13 = x.natAbs) (fy : m 15 = y.natAbs) (reg : Addr H W 23)
    (bits : 2*w+7 ≤ W) (hx : x.natAbs ≤ 2^w) (hy : y.natAbs ≤ 2^w) :
    ∃ t, Eval H W signs m t 10 ∧ t 13 = x ∧ t 15 = y ∧
      (∀ i, i ≠ 13 → i ≠ 15 → i ≠ 17 → i ≠ 19 → t i = m i) := by
  have r₇ : Addr H W 7 := reg.down (by decide)
  have r₁₃ : Addr H W 13 := reg.down (by decide)
  have r₁₅ : Addr H W 15 := reg.down (by decide)
  have r₁₇ : Addr H W 17 := reg.down (by decide)
  have r₁₉ : Addr H W 19 := reg.down (by decide)
  have r₂₁ : Addr H W 21 := reg.down (by decide)
  let d := pair x y
  have nonneg : 0 ≤ d := pair_nonneg _ _
  have fits (a : Int) (ha : 0 ≤ a) (le : a ≤ d) : Data W a := by
    have cap : d.natAbs ≤ 2^(2*w+5) := pair_bound hx hy
    exact Nat.le_trans (Kron.width_of_pow (show a.natAbs ≤ 2^(2*w+5) by omega)) bits
  let m₁ := write m 17 (d/2)
  have e₁ := Eval.binary .div (m:=m) r₁₇ r₂₁ r₇ (fits (d/2) (by omega) (by omega))
    (by simp [Bin.apply,packed,two,d])
  let m₂ := write m₁ 19 (d/2/2)
  have e₂ := Eval.binary .div (m:=m₁) r₁₉ r₁₇ r₇ (fits (d/2/2) (by omega) (by omega))
    (by simp [Bin.apply,m₁,write,two])
  let m₃ := write m₂ 19 (d/2/2*2)
  have e₃ := Eval.binary .mul (m:=m₂) r₁₉ r₁₉ r₇ (fits (d/2/2*2) (by omega) (by omega))
    (by simp [Bin.apply,m₂,m₁,write,two])
  let m₄ := write m₃ 19 (d/2-d/2/2*2)
  have e₄ := Eval.binary .sub (m:=m₃) r₁₉ r₁₇ r₁₉ (fits (d/2-d/2/2*2) (by omega) (by omega))
    (by simp [Bin.apply,m₃,m₂,m₁,write])
  let m₅ := write m₄ 13 x
  have e₅ := restore_eval (m:=m₄) (x:=x) (by simp [m₄,m₃,m₂,m₁,write,zero])
    (by simp [m₄,m₃,m₂,m₁,write,fx]) (by rw [show m₄ 19 = d/2-d/2/2*2 by simp [m₄]]; exact first_sign x y)
    r₁₉ r₁₃ (Nat.le_trans (Kron.width_of_pow hx) (by omega))
  let m₆ := write m₅ 19 (d/2*2)
  have e₆ := Eval.binary .mul (m:=m₅) r₁₉ r₁₇ r₇ (fits (d/2*2) (by omega) (by omega))
    (by simp [Bin.apply,m₅,m₄,m₃,m₂,m₁,write,two])
  let m₇ := write m₆ 19 (d-d/2*2)
  have e₇ := Eval.binary .sub (m:=m₆) r₁₉ r₂₁ r₁₉ (fits (d-d/2*2) (by omega) (by omega))
    (by simp [Bin.apply,m₆,m₅,m₄,m₃,m₂,m₁,write,packed,d])
  have e₈ := restore_eval (m:=m₇) (x:=y) (by simp [m₇,m₆,m₅,m₄,m₃,m₂,m₁,write,zero])
    (by simp [m₇,m₆,m₅,m₄,m₃,m₂,m₁,write,fy])
    (by rw [show m₇ 19 = d-d/2*2 by simp [m₇]]; exact second_sign x y)
    r₁₉ r₁₅ (Nat.le_trans (Kron.width_of_pow hy) (by omega))
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈)))))),
    by simp [m₇,m₆,m₅,write],write_same ..,?_⟩
  intro i a b c e
  simp [m₇,m₆,m₅,m₄,m₃,m₂,m₁,write,a,b,c,e]

end MSSC.RAM.Flow.Pack
