import MSSC.PackFrontBatch

/-! Every true prefix in the batch occurs exactly once. -/
namespace MSSC.Edition2.Dense.Parcel
open Block Masks

variable {m d r : Nat} {p : Sheet m d r} (w : Parcel p)

theorem in_batch (i : w.Position) :
    w.q.batch w.u (w.q.row (w.cell i).code) = w.start := by
  rw [← w.cell_row]
  exact w.q.batch_id _ _ (w.localLine i).isLt

def position (c : w.v.Front) :=
  w.q.key c.code + w.columns*w.q.localRow w.u (w.q.row c.code)

theorem position_lt (c : w.v.Front) : w.position c < w.candidates := by
  have x := w.q.key_lt c.code
  have y := Nat.mul_le_mul_left w.columns (w.q.local_lt w.u (w.q.row c.code))
  rw [Nat.mul_succ,Nat.mul_comm w.columns (w.q.live w.u)] at y
  change w.q.key c.code < w.columns at x
  change _ < w.q.live w.u * w.columns
  unfold position
  omega

theorem code_position (c : w.v.Front)
    (here : w.q.batch w.u (w.q.row c.code) = w.start) :
    w.code (w.position c) = c.code := by
  have lt : w.q.key c.code < w.columns := w.q.key_lt _
  rw [code,line,col,position,Nat.add_mul_div_left _ _ w.columns_pos,Nat.div_eq_of_lt lt,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,global,← here,
    w.q.global_id,w.q.readback]

theorem complete (c : w.v.Front) (same : c.J = w.j)
    (here : w.q.batch w.u (w.q.row c.code) = w.start) :
    ∃ i : w.Position, w.cell i = c := by
  have h : w.q.width = w.v.z.n - w.v.z.j := by
    have a := c.width
    rw [Cell.free,same] at a
    exact a
  have e : w.position c ∈ w.kept :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (w.position_lt c),by
      rw [good,w.code_position c here,h,c.code_count];exact beq_self_eq_true _⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp e
  refine ⟨i,Cell.ext ?_ same.symm⟩
  change scatter _ (Suffix.flip _ w.j) (w.code (w.kept.get i)) = _
  rw [hi,w.code_position c here,← same]
  exact c.restore

end MSSC.Edition2.Dense.Parcel
