import MSSC.ButterflyTransform

/-! Multiply two consecutive transformed cubes pointwise in the upper
range. The lower range and the transform registers are preserved. -/
namespace MSSC.RAM.Flow.Butterfly
open Suffix

def multiply : Cmd :=
  .seq (.op (.add 18 10 2))
  (.seq (.op (.sub 19 10 12))
  (.seq (.op (.add 20 12 2))
        (zip .mul)))

theorem mul_small {n w v : Nat} {x y : Cube n} (sx : Small w x) (sy : Small v y) :
    Small (w+v) (Cube.zip (· * ·) x y) := by
  intro i
  rw [Cube.atMask_zip,Int.natAbs_mul,Nat.pow_add]
  exact Nat.mul_le_mul (sx i) (sy i)

theorem multiply_eval {n w v H W p : Nat} {x y : Cube n} {m : Mem}
    (hx : Holds m (p+2^n) x) (hy : Holds m p y) (sx : Small w x) (sy : Small v y)
    (reg : Regs m (p+2^n) 0 n) (far : 64 ≤ p) (last : Addr H W (p+2^n+2^n))
    (bits : w+v+2 ≤ W) :
    ∃ t, Eval H W multiply m t (9*2^n+4) ∧ Regs t (p+2^n) 0 n ∧
      Holds t (p+2^n) (Cube.zip (· * ·) x y) ∧
      (∀ j, (j < 18 ∨ 22 < j) → (j < p+2^n ∨ p+2^n+2^n ≤ j) → t j = m j) := by
  have pos := Nat.two_pow_pos n
  have a₂ : Addr H W 2 := last.down (by omega)
  have a₁₀ : Addr H W 10 := last.down (by omega)
  have a₁₂ : Addr H W 12 := last.down (by omega)
  have a₁₈ : Addr H W 18 := last.down (by omega)
  have a₁₉ : Addr H W 19 := last.down (by omega)
  have a₂₀ : Addr H W 20 := last.down (by omega)
  have hi : Addr H W (p+2^n) := last.down (by omega)
  have lo : Addr H W p := last.down (by omega)
  have len : Addr H W (2^n) := last.down (by omega)
  let s₁ := write m 18 ((p+2^n : Nat) : Int)
  let s₂ := write s₁ 19 p
  let s := write s₂ 20 ((2^n : Nat) : Int)
  have e₁ := Eval.binary .add (m:=m) a₁₈ a₁₀ a₂ hi.data
    (by simp [Bin.apply,reg.base,reg.z])
  have e₂ := Eval.binary .sub (m:=s₁) a₁₉ a₁₀ a₁₂ lo.data
    (by simp [Bin.apply,s₁,write,reg.base,reg.size])
  have e₃ := Eval.binary .add (m:=s₂) a₂₀ a₁₂ a₂ len.data
    (by simp [Bin.apply,s₂,s₁,write,reg.size,reg.z])
  have save (j : Nat) (hj : j < 18 ∨ 22 < j) : s j = m j := by
    simp [s,s₂,s₁,write,show j ≠ 18 by omega,show j ≠ 19 by omega,show j ≠ 20 by omega]
  have x' : Holds s (p+2^n) x := hx.frame (fun j _ _ => save j (by omega))
  have y' : Holds s p y := hy.frame (fun j _ _ => save j (by omega))
  have data := Holds.zip_data (b:=.mul) x' y' sx sy (mul_small sx sy)
    (W:=W) (by omega) (by omega) bits
  obtain ⟨t,ev,_,cells,keep⟩ := zip_eval .mul
    ((save 2 (by omega)).trans reg.z) ((save 3 (by omega)).trans reg.o)
    (hi:=p+2^n) (by simp [s,s₂,s₁,write]) (by simp [s,s₂,write])
    (write_same ..) far (Nat.le_refl _) last data
  have low (j : Nat) (hj : j < 18) : t j = m j :=
    (keep j (Or.inl hj) (by omega)).trans (save j (Or.inl hj))
  refine ⟨_,?_,⟨(low 2 (by decide)).trans reg.z,(low 3 (by decide)).trans reg.o,
    (low 10 (by decide)).trans reg.base,(low 11 (by decide)).trans reg.count,
    (low 12 (by decide)).trans reg.size,(low 13 (by decide)).trans reg.num,
    (low 14 (by decide)).trans reg.two⟩,Holds.zip .mul x' y' cells,
    fun j hj out => (keep j hj out).trans (save j hj)⟩
  rw [show 9*2^n+4 = 1+(1+(1+(9*2^n+1))) by omega]
  exact e₁.seq (e₂.seq (e₃.seq ev))

end MSSC.RAM.Flow.Butterfly
