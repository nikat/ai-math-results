import MSSC.PackColumnRead

/-! Reading all four pieces after collecting the retained columns.
Each field has one fixed block length throughout an instance. -/
namespace MSSC.Edition2.Rows
open Covering

theorem Deck.field_lengths (d : Deck) (x z y i : Nat) :
    let p := d.pieces x z y i
    p.g.length = d.core.g.length ∧ p.y.length = d.core.y.length ∧
    p.z.length = d.core.z.length ∧ p.blocks.length = d.core.b*d.H.length := by
  simp only [Deck.pieces,Pieces.cut,List.length_take,List.length_drop,Deck.row_len,
    Nat.min_eq_left d.good_size]
  rw [Task.sizes]
  omega

namespace DeckRead
variable {I : Type} {S : Scope I} {d : I → Deck} (r : DeckRead S d)
    {x z y : I → Nat}
include r

theorem group (shift : Reads S x) (bits : Reads S z) (choices : Reads S y) :
    PieceRead S (fun i => (d i).group (x i) (z i) (y i)) := by
  let row := fun i => (d i).pieces (x i) (z i) (y i)
  have pick {J : Type} {D : Scope J} {p : J → I} (h : View S D p) {j : J → Nat} (c : Reads D j)
      (mem : ∀ i, j i ∈ List.range (d (p i)).s) :
      PieceRead D (fun i => row (p i) (j i)) :=
    (r.view h).pieces (shift.view h) (bits.view h) (choices.view h) c
      ((r.s_small.view h).le fun i => Nat.le_of_lt (List.mem_range.mp (mem i)))
  have a := TaskRead.fixed r.core
  have b := VectorRead.range r.s r.s_small
  simp only [Deck.group,Pieces.collect,List.flatMap_map]
  constructor
  · apply b.flat a.g.length a.g.size (fun i j _ => ((d i).field_lengths _ _ _ j).1)
    exact fun h _ c mem => (pick h c mem).g
  · apply b.flat a.y.length a.y.size (fun i j _ => ((d i).field_lengths _ _ _ j).2.1)
    exact fun h _ c mem => (pick h c mem).y
  · apply b.flat a.z.length a.z.size (fun i j _ => ((d i).field_lengths _ _ _ j).2.2.1)
    exact fun h _ c mem => (pick h c mem).z
  · apply b.flat (a.b.mul r.letter.vector.length) (a.small.mul r.letter.vector.size)
      (fun i j _ => ((d i).field_lengths _ _ _ j).2.2.2)
    exact fun h _ c mem => (pick h c mem).blocks

theorem unused (shift : Reads S x) (bits : Reads S z) (choices : Reads S y) :
    VectorRead S (fun i => (d i).unused (x i) (z i) (y i)) := by
  have v := VectorRead.range r.s r.s_small
  have m := (TaskRead.fixed r.core).size r.letter.vector
  have last := r.n.sub (r.R.mul r.q)
  have tail := VectorRead.range last (r.n_small.le fun _ => Nat.sub_le ..)
  unfold Deck.unused
  apply VectorRead.append
  · apply v.flat (r.D0.select id) r.D0.poly
    · intro i j _
      rw [List.length_drop,Deck.row_len]
      rfl
    intro J E p h j c mem
    have short := (r.s_small.view h).le (b:=j) fun i => Nat.le_of_lt (List.mem_range.mp (mem i))
    exact ((r.view h).row (shift.view h) (bits.view h) (choices.view h) c short).drop (m.view h)
  · apply VectorRead.append
    · apply (r.drop bits).flat r.R r.height.poly
      · intros; rw [Rows.column,List.length_map,List.length_range]
      exact fun h _ c _ => (r.view h).column (shift.view h) c
    · apply tail.map
      exact fun h _ c _ => ((r.R.mul r.q).view h).add c

theorem order (shift : Reads S x) (bits : Reads S z) (choices : Reads S y)
    {w : I → Nat} (guess : Reads S w) :
    VectorRead S (fun i => (d i).order (x i) (z i) (y i) (w i)) :=
  let a := r.group shift bits choices
  let v := r.unused shift bits choices
  let b := assign_readable (ternary_readable guess r.E r.E_small) (r.extra.all r.letter.vector) v
  (a.join (PieceRead.cut r.extra b)).order

theorem count : Reads S (fun i => (d i).count) :=
  (((r.q.power r.R r.height.poly).mul ((Reads.const _ 2).power r.q r.small)).mul
    ((r.menu.select List.length).power r.s r.s_small)).mul
    ((Reads.const _ 3).power r.E r.E_small)

end DeckRead
end MSSC.Edition2.Rows
