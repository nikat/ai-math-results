import MSSC.PackSliceCellMask

/-! A slice enumerates precisely the cells preserving the first quota
under the displacement. The key and both row numbers can be recovered
from the cell, even in the presence of empty slices. -/
namespace MSSC.Edition2.Masks.Join
open Binary

theorem restore_cell (z : Zone) (delta : Nat) (c : Cell z.n z.i z.j)
    (wt : ones z.n (c.I ^^^ change z.n delta c.J) = z.i) :
    ∃ (k : Fin (2^z.n)) (x : Fin (slice z delta k.val).left)
      (y : Fin (slice z delta k.val).right),
      (slice z delta k.val).cell k.isLt rfl x y = c := by
  let e := c.I ^^^ change z.n delta c.J
  have small : e < 2^z.n := Nat.xor_lt_two_pow c.wI (change_lt c.wJ _)
  let k : Fin (2^z.n) := ⟨keyLeft z.n delta e c.O,keyLeft_lt small c.O_lt _⟩
  let s := slice z delta k.val
  have ao : ones z.n c.O = z.l := by rw [c.O_count,Zone.n]; omega
  have dis : Apart z.n c.O c.J := apart_flip.mpr c.split.2.2.1
  have move : e = remainder z.n c.O c.J ^^^ change z.n delta c.J := by rw [c.recover]
  obtain ⟨hx,hy,_,ho,hj⟩ := Slice.restore (p:=s) small c.O_lt c.wJ wt ao c.aJ dis move rfl
  refine ⟨k,⟨s.leftNo e,hx⟩,⟨s.rightNo c.J,hy⟩,Cell.ext ?_ hj⟩
  change remainder z.n (s.O (s.leftNo e)) (s.J (s.rightNo c.J)) = c.I
  rw [ho,hj,c.recover]

def cell_coordinates (z : Zone) (delta : Nat) (c : Cell z.n z.i z.j) : Nat × Nat × Nat :=
  let e := c.I ^^^ change z.n delta c.J
  let k := keyLeft z.n delta e c.O
  let s := slice z delta k
  (k,s.leftNo e,s.rightNo c.J)

theorem coordinates_cell (z : Zone) (delta : Nat) (k : Fin (2^z.n))
    (x : Fin (slice z delta k.val).left) (y : Fin (slice z delta k.val).right) :
    cell_coordinates z delta ((slice z delta k.val).cell k.isLt rfl x y) =
      (k.val,x.val,y.val) := by
  let s := slice z delta k.val
  obtain ⟨_,_,_,_,_,key,num⟩ := Slice.validL k.isLt x.isLt
  have row := (Slice.validR k.isLt y.isLt).2.2.2.2.2
  change keyLeft z.n delta (s.E x.val) (s.O x.val) = k.val at key
  change (let e := (s.cell k.isLt rfl x y).I ^^^ change s.n s.d (s.cell k.isLt rfl x y).J
          let t := keyLeft z.n delta e (s.cell k.isLt rfl x y).O
          (t,(slice z delta t).leftNo e,(slice z delta t).rightNo (s.cell k.isLt rfl x y).J)) = _
  dsimp only
  rw [s.cell_E k.isLt rfl x y,s.cell_O k.isLt rfl x y,key,s.cell_J k.isLt rfl x y]
  exact Prod.ext rfl (Prod.ext num row)

theorem cell_inj {z : Zone} {delta : Nat} {k k' : Fin (2^z.n)}
    {x : Fin (slice z delta k.val).left} {y : Fin (slice z delta k.val).right}
    {x' : Fin (slice z delta k'.val).left} {y' : Fin (slice z delta k'.val).right}
    (h : (slice z delta k.val).cell k.isLt rfl x y =
      (slice z delta k'.val).cell k'.isLt rfl x' y') :
    k = k' ∧ x.val = x'.val ∧ y.val = y'.val := by
  have e := congrArg (cell_coordinates z delta) h
  rw [coordinates_cell,coordinates_cell,Prod.mk.injEq,Prod.mk.injEq] at e
  exact ⟨Fin.ext e.1,e.2⟩

namespace Slice.Input
open Combinations Covering.Quota

theorem read_cell {A : Type} {S : Scope A} {s : A → Slice} (h : Input S s)
    (dim : ∀ i, (s i).n = (s i).i+(s i).j+(s i).l)
    (x : ∀ i, Fin (s i).left) (y : ∀ i, Fin (s i).right)
    (idx : Reads S fun i => (x i).val) (idy : Reads S fun i => (y i).val) :
    Reads S fun i => ((s i).cell (h.K i) (dim i) (x i) (y i)).index.val := by
  have first := h.I idx idy (fun i => (x i).isLt) (fun i => (y i).isLt)
  have second := h.J idy (fun i => (y i).isLt)
  have free := second.flip h.n h.N (fun i => (validR (h.K i) (y i).isLt).1)
  have code := h.n.gather free first h.N
  have cap := h.N.le (b:=fun i => (s i).n-(s i).j) (fun _ => Nat.sub_le ..)
  have width := h.n.sub h.j
  exact ((read_rank h.n h.j second h.N).mul (read_ways width h.i cap)).add
    (read_rank width h.i code cap)

end Slice.Input
end MSSC.Edition2.Masks.Join
