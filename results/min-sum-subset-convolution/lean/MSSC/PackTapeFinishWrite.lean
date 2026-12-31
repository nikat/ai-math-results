import MSSC.PackTapeFinishRows

/-! Traverse all three words of every record. The current quotient
by three determines the mask and its remainder selects the column.
The two flag readers are specialized to fixed column numbers. -/
namespace MSSC.Edition2.Tape.EndPass
open RAM RAM.Flow
noncomputable section

variable {g : Nat} {H : Tape g → Nat} {d : Tape g → Mem}

def during (H : Tape g → Nat) (d : Tape g → Mem) :=
  fillScope ((scope g H).update d) start length word

theorem high (room : ∀ x, x.base 0 ≤ H x) (x : Tape g) :
    132*2^x.n ≤ x.off+H x :=
  Nat.le_trans (x.high 0) (Nat.add_le_add_left (room x) _)

theorem preserved (ge : 5 ≤ g) (room : ∀ x, x.base 0 ≤ H x)
    (frame : ∀ x j, 80 ≤ j → j < x.base 0 → d x j = x.data j) :
    Live (during H d) Sigma.fst := by
  have old := (Tape.live (high room)).pre (Sigma.fst (β:=fun x => Fin (length x)))
  apply Live.bind
  refine ⟨old.size,old.dimReg,old.bitReg,old.offReg,old.room,?_,?_,?_⟩
  · intro a z
    exact kept_minimum a.1 (k:=a.2.val) ge (frame a.1) z
  · intro a z
    have inside := z.isLt
    exact (kept_arrays a.1 ge (frame a.1) (Nat.le_of_lt a.2.isLt)
      (Scale.start a.1.n+z.val) (by unfold Scale.start Pack.base; omega)
      (by unfold Scale.start Pack.base; omega)).trans (a.1.ready.lword z)
  · intro a z
    have inside := z.isLt
    exact (kept_arrays a.1 ge (frame a.1) (Nat.le_of_lt a.2.isLt)
      (Scale.start a.1.n+2^a.1.n+z.val) (by unfold Scale.start Pack.base; omega)
      (by unfold Scale.start Pack.base; omega)).trans (a.1.ready.rword z)

theorem read_word (live : Live (during H d) Sigma.fst) (reader : FlagReader H d)
    (idx : Reads (during H d) fun i => i.2.val) :
    Read (during H d) (fun i => word i.1 i.2.val) := by
  have bound (a : Cursor (length (g:=g))) : a.2.val/3 < 2^a.1.n := by
    have h := a.2.isLt
    unfold length at h
    omega
  let z := fun a : Cursor (length (g:=g)) => (⟨a.2.val/3,bound a⟩ : Index a.1.n)
  have same (a : Cursor (length (g:=g))) (j : Nat) (hj : a.1.base 0 ≤ j) :
      (during H d).data a j = d a.1 j := above a.1 (Nat.le_of_lt a.2.isLt) hj
  have mask := idx.div (.const _ 3)
  have col := idx.mod (.const _ 3)
  have prev := live.minima (i:=z) mask
  have first := reader 0 (by decide) live (fun _ => rfl) same z mask
  have second := reader 1 (by decide) live (fun _ => rfl) same z mask
  apply (Read.ifPos col ((Read.sub col (.literal _ 1)).ifPos second first) prev).congr
  intro a
  simp only [word,dite_eq_left (bound a),z,AxisK.minima]
  split <;> split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem fill (ge : 5 ≤ g) (room : ∀ x, x.base 0 ≤ H x)
    (frame : ∀ x j, 80 ≤ j → j < x.base 0 → d x j = x.data j)
    (reader : FlagReader H d) :
    Write ((scope g H).update d) (fun x => partialRows x (d x) (length x)) length := by
  let S := (scope g H).update d
  have old := Tape.live (high room)
  have dim : Reads S (fun x => x.n) := Reads.register old.dimReg (short_poly old.nSize)
  have count : Reads S length :=
    (Reads.const _ 3).mul ((Reads.const _ 2).power dim old.nSize)
  have live := preserved ge room frame
  have idx := Read.at_index count (block S start word)
  have base : Reads (during H d) (fun a => start a.1) :=
    ((Reads.const _ 64).add ((Reads.const _ 3).mul live.count)).sub live.off
  exact Write.fill count base (read_word live reader idx)
    (fun x => Nat.le_trans (below x) (room x))

end
end MSSC.Edition2.Tape.EndPass
