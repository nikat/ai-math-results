import MSSC.PackSliceCell
import MSSC.PackMaskKernelMotion

/-! For one letter the split and join key are fixed. The donor and
union depend only on the left row, and the partner and motion depend
only on the right row. -/
namespace MSSC.Edition2.Block.Sheet
open Mask Masks Dense.Pattern

variable {m d r : Nat} (p : Sheet m d r)

def tile (a : Addr p.L.t) (k : Fin (2^m)) : Join.Slice :=
  ⟨m,p.L.need,p.L.q,m-p.L.need-p.L.q,p.shift a,k.val⟩

variable (cap : p.L.need+p.L.q ≤ m) (a : Addr p.L.t) (i : Fin r) (k : Fin (2^m))

theorem tileDim (cap : p.L.need+p.L.q ≤ m) (a : Addr p.L.t) (k : Fin (2^m)) :
    (p.tile a k).n = (p.tile a k).i + (p.tile a k).j + (p.tile a k).l := by
  dsimp only [tile]
  omega

variable (x : Fin (p.tile a k).left) (y : Fin (p.tile a k).right)

include cap in
def tileCell : Fin p.cells :=
  p.encode i ((p.tile a k).cell k.isLt (p.tileDim cap a k) x y)

theorem tileSplit : p.split (p.tileCell cap a i k x y) = i := p.split_encode ..

theorem tileFront :
    p.cell (p.tileCell cap a i k x y) =
      (p.tile a k).cell k.isLt (p.tileDim cap a k) x y :=
  p.cell_encode i ((p.tile a k).cell k.isLt (p.tileDim cap a k) x y)

theorem tileE : p.E a (p.tileCell cap a i k x y) = (p.tile a k).E x.val := by
  rw [E,tileFront]
  exact (p.tile a k).cell_E k.isLt (p.tileDim cap a k) x y

theorem tileValid : ones m (p.E a (p.tileCell cap a i k x y)) = p.L.need := by
  rw [tileE]
  exact (Join.Slice.validL k.isLt x.isLt).2.2.1

theorem tileJ : (p.cell (p.tileCell cap a i k x y)).J = (p.tile a k).J y.val := by
  rw [tileFront]
  rfl

theorem tileUnion :
    (p.cell (p.tileCell cap a i k x y)).I ^^^ (p.cell (p.tileCell cap a i k x y)).J =
      Suffix.flip m ((p.tile a k).O x.val) := by
  rw [tileFront]
  let s := p.tile a k
  change Join.remainder m (s.O x.val) (s.J y.val) ^^^ s.J y.val = Suffix.flip m (s.O x.val)
  rw [Join.remainder,Suffix.flip,Nat.xor_assoc (s.O x.val),Nat.xor_comm (s.J y.val),
    Nat.xor_assoc,Nat.xor_assoc (2^m-1),Nat.xor_self,Nat.xor_zero]
  rfl

theorem tileRow (z : Fin (p.tile a k).right) (b : Fin p.cuts) :
    p.X a (p.tileCell cap a i k x y) b = p.X a (p.tileCell cap a i k x z) b ∧
    (p.cell (p.tileCell cap a i k x y)).I ^^^ (p.cell (p.tileCell cap a i k x y)).J =
      (p.cell (p.tileCell cap a i k x z)).I ^^^ (p.cell (p.tileCell cap a i k x z)).J := by
  have formula (u : Fin p.cells) :
      p.X a u b = p.first (put (p.order (p.split u)) (p.E a u) (p.U b)) := rfl
  simp only [formula,tileSplit,tileE,tileUnion,and_self]

theorem tileCol (x y : Fin (p.tile a k).left) (z : Fin (p.tile a k).right) (b : Fin p.cuts) :
    p.Y (p.tileCell cap a i k x z) b = p.Y (p.tileCell cap a i k y z) b ∧
    Motion.letter p (p.tileCell cap a i k x z) a =
      Motion.letter p (p.tileCell cap a i k y z) a := by
  simp only [Y,Motion.letter,Motion.delta,tileSplit,tileJ,and_self]

/- Only the three quotas of a zone are used to recover its key.
The weight parameters drop out of this specialization. -/
private def quotaZone (u v w : Nat) : Binary.Zone :=
  ⟨u,v,w,1,1,1,Nat.zero_lt_one,Nat.zero_lt_one,Nat.zero_lt_one⟩

private def quotaSlice (n u v w delta : Nat) (k : Fin (2^n)) : Join.Slice :=
  ⟨n,u,v,w,delta,k.val⟩

private theorem quotaRestore {n u v w : Nat} (dim : n = u+v+w)
    (delta : Nat) (c : Cell n u v) (ok : ones n (c.I ^^^ Join.change n delta c.J) = u) :
    ∃ (k : Fin (2^n)) (x : Fin (quotaSlice n u v w delta k).left)
      (y : Fin (quotaSlice n u v w delta k).right),
      (quotaSlice n u v w delta k).cell k.isLt dim x y = c := by
  subst n
  exact Join.restore_cell (quotaZone u v w) delta c ok

private theorem quotaInj {n u v w : Nat} (dim : n = u+v+w)
    (delta : Nat) {k k' : Fin (2^n)}
    {x : Fin (quotaSlice n u v w delta k).left} {y : Fin (quotaSlice n u v w delta k).right}
    {x' : Fin (quotaSlice n u v w delta k').left} {y' : Fin (quotaSlice n u v w delta k').right}
    (e : (quotaSlice n u v w delta k).cell k.isLt dim x y =
      (quotaSlice n u v w delta k').cell k'.isLt dim x' y') :
    k = k' ∧ x.val = x'.val ∧ y.val = y'.val := by
  subst n
  exact Join.cell_inj (z:=quotaZone u v w) (delta:=delta) (k:=k) (k':=k')
    (x:=x) (y:=y) (x':=x') (y':=y') e

theorem tileRestore (c : Fin p.cells) (ok : ones m (p.E a c) = p.L.need) :
    ∃ (i : Fin r) (k : Fin (2^m)) (x : Fin (p.tile a k).left)
      (y : Fin (p.tile a k).right), p.tileCell cap a i k x y = c := by
  have dim : m = p.L.need+p.L.q+(m-p.L.need-p.L.q) := by omega
  obtain ⟨k,x,y,e⟩ := quotaRestore dim (p.shift a) (p.cell c) ok
  exact ⟨p.split c,k,x,y,(congrArg (p.encode (p.split c)) e).trans (p.encode_cell c)⟩

theorem tileInj {cap : p.L.need+p.L.q ≤ m} {a : Addr p.L.t} {i i' : Fin r}
    {k k' : Fin (2^m)} {x : Fin (p.tile a k).left} {y : Fin (p.tile a k).right}
    {x' : Fin (p.tile a k').left} {y' : Fin (p.tile a k').right}
    (h : p.tileCell cap a i k x y = p.tileCell cap a i' k' x' y') :
    i = i' ∧ k = k' ∧ x.val = x'.val ∧ y.val = y'.val := by
  have dim : m = p.L.need+p.L.q+(m-p.L.need-p.L.q) := by omega
  have line := congrArg p.split h
  rw [tileSplit,tileSplit] at line
  have e := congrArg p.cell h
  rw [tileFront,tileFront] at e
  exact ⟨line,quotaInj dim (p.shift a) (k:=k) (k':=k') (x:=x) (y:=y) (x':=x') (y':=y') e⟩

end MSSC.Edition2.Block.Sheet
