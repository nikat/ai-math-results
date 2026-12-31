import MSSC.FlowPowers
import MSSC.RadixProduct

/-! Reuse the existing doubling loop. Register 4 is also used by
the binary weight computation, so restore the constant two. -/
namespace MSSC.RAM.Flow.Radix

def power : Cmd := .seq (Scale.compute 33 34) (.op (.literal 4 2))

variable {n k H W e : Nat} {m : Mem}

theorem nat_data (bits : e+2 ≤ W) : Data W (e : Int) := by
  change e.log2+2 ≤ W
  have := Nat.log2_le_self e
  omega

theorem power_eval (z : m 2 = 0) (o : m 3 = 1) (num : m 33 = e)
    (reg : Addr H W 34) (bits : e+4 ≤ W) :
    ∃ t, Eval H W power m t (4*e+5) ∧ t 4 = 2 ∧ t 34 = (2:Int)^e ∧
      (∀ j, j ≠ 4 → j ≠ 7 → j ≠ 34 → t j = m j) := by
  obtain ⟨s,ev,result,keep⟩ := Scale.compute_eval z o num (reg.down (by decide))
    bits (Nat.le_refl _) (reg.down (by decide)) reg
  have set : Eval H W (.op (.literal 4 2)) s (write s 4 2) 1 :=
    .op (.literal (reg.down (by decide)) (reg.down (j:=2) (by decide)).data)
  exact ⟨_,ev.seq set,write_same ..,by simp [write,result],
    fun j a b c => (write_other a _ _).trans (keep _ a b c)⟩

theorem payload_ge (n k : Nat) : (n+1)*stride k ≤ payload n k :=
  Nat.le_mul_of_pos_left _ (by omega)

theorem payload_exp (n k : Nat) {v : Nat} (h : v ≤ (n+1)*stride k) :
    (2*n+1)*v ≤ payload n k := Nat.mul_le_mul_left _ h

end MSSC.RAM.Flow.Radix
