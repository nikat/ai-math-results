import MSSC.PackEvidenceReader

/-! Clear the eighty words used by the microprograms. The relocated
inputs, scaled words and all three fields of each record lie above
the cleared interval, even at the largest permitted register offset. -/
namespace MSSC.Edition2.Evidence
open RAM RAM.Flow
variable {g : Nat}

def cleared (x : Tape g) := region x.data 0 80 (fun _ => 0)
def ready (g : Nat) := (Tape.scope g (Tape.base 0)).update cleared

theorem clear_above (x : Tape g) (j : Nat) (hi : 80 ≤ j) : cleared x j = x.data j :=
  ite_eq_right (by omega)

theorem clear_below (x : Tape g) (j : Nat) (lo : j < 80) : cleared x j = 0 :=
  ite_eq_left (by omega)

theorem reg_room (x : Tape g) : 80 ≤ x.base 0 := by
  have := x.small
  have := x.high 0
  have := Nat.two_pow_pos x.n
  omega

theorem clear_write {H : Tape g → Nat} (room : ∀ x, x.base 0 ≤ H x) :
    Write (Tape.scope g H) cleared (fun _ => 80) :=
  Write.fill (base:=fun _ => 0) (f:=fun _ _ => 0) (Reads.const _ 80)
    (Reads.const _ 0) (Read.literal _ 0) (fun x => Nat.le_trans (reg_room x) (room x))

theorem ready_live (ge : 5 ≤ g) : Live (ready g) id := by
  have old := Tape.live (g:=g) (H:=Tape.base 0) (fun x => x.high 0)
  refine ⟨old.size,old.dimReg,old.bitReg,old.offReg,old.room,?_,?_,?_⟩
  · intro x j
    have low := x.small
    have p : 32 ≤ 2^x.n := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans ge x.large)
    exact (clear_above x (recordAddr x.n j.val-x.off) (by unfold recordAddr;omega)).trans
      (old.rows x j)
  · intro x j
    have low := x.small
    have := Nat.two_pow_pos x.n
    exact (clear_above x (Scale.start x.n+j.val-x.off) (by unfold Scale.start Pack.base;omega)).trans
      (old.left x j)
  · intro x j
    have low := x.small
    have := Nat.two_pow_pos x.n
    exact (clear_above x (Scale.start x.n+2^x.n+j.val-x.off)
      (by unfold Scale.start Pack.base;omega)).trans (old.right x j)

end MSSC.Edition2.Evidence
