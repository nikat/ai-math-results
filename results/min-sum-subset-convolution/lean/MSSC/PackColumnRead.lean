import MSSC.PackDeckRead

/-! Programs for the shifted columns and the common table. All three
counters have polynomial bit length, even though the mask and the
table-index vector can range over exponentially many choices. -/
namespace MSSC.Edition2.Rows.DeckRead
open Covering

variable {I : Type} {S : Scope I} {d : I → Deck} (r : DeckRead S d)
    {x z y k : I → Nat}
include r

theorem front (bits : Reads S z) : VectorRead S (fun i => Rows.front (d i).q (flag (z i))) := by
  have ok : PredicateRead S (fun i => List.range (d i).q) (fun i => flag (z i)) := by
    intro J D p h j c mem
    have le := (r.small.view h).le (b:=j) fun i => Nat.le_of_lt (List.mem_range.mp (mem i))
    have a := (bits.view h).bit (k:=j) c le
    apply (a.ite_eq (.const _ 1) (.const _ 1) (.const _ 0)).congr
    intro i
    change (if digit 2 (z (p i)) (j i) = 1 then 1 else 0) = (flag (z (p i)) (j i)).toNat
    unfold flag
    by_cases e : digit 2 (z (p i)) (j i) = 1
    · simp [e]
    rw [beq_eq_false_iff_ne.mpr e,ite_eq_right e]; rfl
  have v := VectorRead.range r.q r.small
  exact (v.filter ok.neg).append (v.filter ok)

theorem keep (bits : Reads S z) : VectorRead S (fun i => (d i).keep (z i)) :=
  (r.front bits).take r.s

theorem drop (bits : Reads S z) : VectorRead S (fun i => (d i).drop (z i)) :=
  (r.front bits).drop r.s

theorem column (shift : Reads S x) (j : Reads S k) :
    VectorRead S (fun i => Rows.column (d i).q (d i).R (digit (d i).q (x i)) (k i)) := by
  unfold Rows.column
  apply (VectorRead.range r.R r.height.poly).map
  intro J D p h v c mem
  have le := (r.height.poly.view h).le (b:=v) fun i => Nat.le_of_lt (List.mem_range.mp (mem i))
  have a : Reads D v := c
  have q := r.q.view h
  exact (a.mul q).add (((j.view h).add ((shift.view h).digit q a le)).mod q)

theorem input (shift : Reads S x) (bits : Reads S z) (j : Reads S k) :
    VectorRead S (fun i => (d i).input (x i) (z i) (k i)) :=
  r.column shift ((r.keep bits).read j)

theorem row (shift : Reads S x) (bits : Reads S z) (choices : Reads S y)
    (j : Reads S k) (small : Poly S.n k) :
    VectorRead S (fun i => (d i).row (x i) (z i) (y i) (k i)) := by
  have menu := r.menu
  have digitRead := choices.digit (menu.select List.length) j small
  obtain ⟨m,bound⟩ := (menu.map List.length).bound
  have digitFixed := digitRead.finite (m:=m) (fun i =>
    Nat.le_trans (Nat.le_of_lt (digit_lt (d i).menu_pos _ _)) (bound i))
  have sel := menu.combine digitFixed (fun v j => v[j]?.getD default)
  exact sel.vector.readOrder (r.input shift bits j)

theorem pieces (shift : Reads S x) (bits : Reads S z) (choices : Reads S y)
    (j : Reads S k) (small : Poly S.n k) :
    PieceRead S (fun i => (d i).pieces (x i) (z i) (y i) (k i)) :=
  PieceRead.cut (TaskRead.fixed r.core) ((r.row shift bits choices j small).take
    ((TaskRead.fixed r.core).size r.letter.vector))

end MSSC.Edition2.Rows.DeckRead
