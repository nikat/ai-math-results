import MSSC.PackTapeFinishWrite

/-! Restore the original physical addresses. The completed records
satisfy the refinement interface with a two-bit bound on each flag. -/
namespace MSSC.Edition2.Tape
open RAM RAM.Flow
noncomputable section
variable {g : Nat}

namespace EndPass
variable (x : Tape g) (d : Mem)

def result := partialRows x d (length x)

theorem record (z : Index x.n) (u : Nat) (small : u < 3) :
    x.restore (result x d) (recordAddr x.n z.val+u) = word x (3*z.val+u) := by
  have low : x.off ≤ recordAddr x.n z.val+u := by
    have := x.small
    unfold recordAddr
    omega
  have limit : 3*z.val+u < length x := by have := z.isLt; unfold length; omega
  rw [restore,ite_eq_right (Nat.not_lt.mpr low),at_index x z u,result,partialRows,
    region_at _ _ _ limit]

theorem original (ge : 5 ≤ g) (frame : ∀ j, 80 ≤ j → j < x.base 0 → d j = x.data j)
    (j : Nat) (hj : j < 10 ∨ 128*2^x.n ≤ j ∧ j < 130*2^x.n) :
    x.restore (result x d) j = x.m j := by
  rcases hj with lo|⟨lo,hi⟩
  · exact ite_eq_left (by have := x.floor; omega)
  · rw [restore,ite_eq_right (by have := x.small; omega)]
    exact kept_arrays x ge frame (Nat.le_refl _) j lo (by omega)

theorem finished (ge : 5 ≤ g) (frame : ∀ j, 80 ≤ j → j < x.base 0 → d j = x.data j) :
    x.Finished (result x d) 2 := by
  have same := original x d ge frame
  have arrays := x.ready.arrays.frame (fun j h => same j
    (by unfold Copy.Protected Pack.base at h; omega))
  have minimum (z : Index x.n) :
      x.restore (result x d) (recordAddr x.n z.val) = x.m (recordAddr x.n z.val) :=
    (record x d z 0 (by decide)).trans (at_minimum x z)
  have zero (z : Index x.n) :
      x.restore (result x d) (recordAddr x.n z.val+1) = x.flag z 0 :=
    (record x d z 1 (by decide)).trans (at_zero x z)
  have one (z : Index x.n) :
      x.restore (result x d) (recordAddr x.n z.val+2) = x.flag z 1 :=
    (record x d z 2 (by decide)).trans (at_one x z)
  have curr : Refine.Current x.β x.k x.left x.right (x.restore (result x d)) := by
    refine ⟨arrays,(same 8 (by omega)).trans x.ready.left,(same 9 (by omega)).trans x.ready.level,?_⟩
    intro i
    change MinimumOn _ _ (x.restore (result x d) (recordAddr x.n i.val))
    rw [minimum]
    exact x.ready.minima i
  refine ⟨curr,?_,?_,?_,?_⟩
  · intro i
    rw [zero,minimum]
    exact flag_pos x i 0
  · intro i
    rw [one,minimum]
    exact flag_pos x i 1
  · intro i
    rw [zero,one]
    exact ⟨(flag_small x i 0).1,(flag_small x i 1).1⟩
  · intro i
    rw [zero,one]
    exact ⟨(flag_small x i 0).2,(flag_small x i 1).2⟩

end EndPass

theorem finish (ge : 5 ≤ g) {H : Tape g → Nat} (room : ∀ x, x.base 0 ≤ H x)
    {d : Tape g → Mem} (frame : ∀ x j, 80 ≤ j → j < x.base 0 → d x j = x.data j)
    (reader : FlagReader H d) :
    ∃ out, Write ((scope g H).update d) out (fun x => 2^x.n) ∧
      ∀ x : Tape g, x.Finished (out x) 2 := by
  exact ⟨_,(EndPass.fill ge room frame reader).reprice (Poly.const _ 3)
    (fun _ => by unfold EndPass.length; omega),fun x => EndPass.finished x _ ge (frame x)⟩

end
end MSSC.Edition2.Tape
