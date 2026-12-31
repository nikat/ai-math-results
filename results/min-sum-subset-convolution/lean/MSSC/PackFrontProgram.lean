import MSSC.PackFrontInverse

/-! Construct the list of admissible outer cells in a batch. Its
size before compaction never exceeds the number of sparse visits
to row and address pairs. -/
namespace MSSC.Edition2.Dense.Parcel
open Block Masks RAM RAM.Flow

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {w : I → Parcel p} {k H : I → Nat}

theorem visits (w : Parcel p) : w.candidates ≤ w.live*2^w.v.t :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) w.q.degree_le)

namespace Input
variable (h : Input S w)
include h

theorem columns : Reads S (fun i => (w i).columns) :=
  (Reads.const _ 2).power h.frame.degree (h.task.T.le fun i => (w i).q.degree_le)

theorem candidates : Reads S (fun i => (w i).candidates) := h.live.mul h.columns

theorem code (idx : Reads S k) (lt : ∀ i, k i < (w i).candidates) :
    Reads S (fun i => (w i).code (k i)) :=
  h.frame.value ((idx.div h.columns).add (h.live.mul h.start)) (idx.mod h.columns)
    (fun i => (w i).row_range ((w i).line_lt (lt i))) (fun i => (w i).col_lt _)

theorem mark (idx : Reads S k) (lt : ∀ i, k i < (w i).candidates) :
    Reads S (fun i => Sort.mark (w i).q.width (w i).good (k i)) := by
  have test := (h.code idx lt).ones h.frame.size h.frame.cap
  apply (test.ite_eq h.task.i idx ((Reads.const _ 2).power h.frame.size h.frame.cap)).congr
  intro i
  simp [Sort.mark,good]

theorem compact (base : Reads S S.h)
    (room : ∀ i, S.h i+2*(w i).candidates+1 ≤ H i) :
    ∃ mem, Write (S.grow H) mem (fun i => (w i).candidates) ∧
      (∀ i j, j < S.h i ∨ S.h i+2*(w i).candidates+1 ≤ j → mem i j = S.data i j) ∧
      Sort.Records ((S.grow H).update mem) (fun i => (w i).kept) :=
  Sort.compact (p:=fun i => (w i).good) h.candidates h.frame.size h.frame.cap
    (fun i => (w i).candidate_bound)
    ((h.view (View.pick S _)).mark h.candidates.index (fun i => i.2.isLt)) base room

end Input
end MSSC.Edition2.Dense.Parcel
