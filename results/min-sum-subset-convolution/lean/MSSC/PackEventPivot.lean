import MSSC.PackStationary

/-! For a moving donor, the highest changed bit is a unit pivot
for every cut of the cell. The choice depends only on the address. -/
namespace MSSC.Edition2.Dense.Trial
open Block FloorFilter FloorFilter.Packed Pack

variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p) (t : Trial)

variable (c : v.Place) (a : v.Address) (u : v.Part)

theorem nonzero_address (h : v.maskMotion c a.val ≠ 0) : a.val ≠ 0 := by
  intro e
  rw [e] at h
  exact h (v.maskMotion_linear c).zero

theorem top_lt (h : v.maskMotion c a.val ≠ 0) :
    (v.maskMotion c a.val).log2 < v.n :=
  (Nat.log2_lt h).mpr (v.maskMotion_lt c a.val)

theorem event_delta (sound : v.Sound) (i : Nat) (hi : i < v.n) :
    (t.event v c a u).delta i =
      (Tags.bit (v.donor c a u) i:Int) - Tags.bit (v.A c u) i := by
  have he : Tags.bit (v.A c u) i + Tags.bit (v.B c u) i = Tags.bit (v.T c) i :=
    sound c u i hi
  change (Tags.bit (v.donor c a u) i:Int) + Tags.bit (v.B c u) i - Tags.bit (v.T c) i = _
  omega

theorem event_pivot (format : p.Format) (sound : v.Sound) (active : v.active c a)
    (h : v.maskMotion c a.val ≠ 0) :
    (t.event v c a u).Pivot v.n (v.maskMotion c a.val).log2 := by
  refine Tags.Record.pivot_of_last _ (event_delta v t c a u sound) (top_lt v c a h) ?_ ?_
  · intro e
    have same : (v.donor c a u).testBit (v.maskMotion c a.val).log2 =
        (v.A c u).testBit (v.maskMotion c a.val).log2 := by
      unfold Tags.bit at e
      simp only [Nat.testBit_eq_decide_div_mod_eq,e]
    rw [v.donor_motion format active,Nat.testBit_xor,Nat.testBit_log2 h] at same
    generalize (v.A c u).testBit (v.maskMotion c a.val).log2 = b at same
    cases b <;> contradiction
  · intro i hi _
    have less := (Nat.log2_lt h).mp hi
    have off : (v.maskMotion c a.val).testBit i = false := by
      simp [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt less]
    apply Binary.bit_eq
    rw [v.donor_motion format active,Nat.testBit_xor,off,Bool.xor_false]

end MSSC.Edition2.Dense.Trial
