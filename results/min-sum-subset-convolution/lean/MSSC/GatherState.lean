import MSSC.JoinGroupTags
import MSSC.OrderStream

/-! The group key is constant. The left tape supplies donor and target
indices. Only the first field of a right label is used for the lookup. -/
namespace MSSC.RAM.Flow.GatherK
open Covering.Join

variable {n B k H W Q a b c x y z r N L : Nat} {m t : Mem}
  {X Y Z : Table n} {g : Index n} {side : Bool} {xs ys : List (Label n)}

def asEntry (i : Label n) : OrderK.Entry := (i.1.val,i.2.val)

def LabelsAt (m : Mem) (a : Nat) (xs : List (Label n)) := OrderK.Tape m a (xs.map asEntry)

def record (side : Bool) (g : Index n) (X Y Z : Table n) (i : Label n) : OrderK.Triple :=
  if side then (g.val,Z i.2-X i.1,leftTag i) else (g.val,Y i.1,rightTag i)

def outputRows (g : Index n) (X Y Z : Table n) (xs ys : List (Label n)) :=
  xs.map (record true g X Y Z) ++ ys.map (record false g X Y Z)

structure Tables (m : Mem) (H W x y z : Nat) (g : Index n) (X Y Z : Table n) : Prop where
  left : m 40 = x
  right : m 41 = y
  target : m 42 = z
  key : m 43 = g.val
  lx : 80 ≤ x
  ly : 80 ≤ y
  lz : 80 ≤ z
  dx : Addr H W (x+2^n)
  dy : Addr H W (y+2^n)
  dz : Addr H W (z+2^n)
  Xat : ∀ i : Index n, m (x+i.val) = X i
  Yat : ∀ i : Index n, m (y+i.val) = Y i
  Zat : ∀ i : Index n, m (z+i.val) = Z i

def Apart (a N b L : Nat) := a+N ≤ b ∨ b+L ≤ a

structure Separate (x y z d b N : Nat) : Prop where
  left : Apart x d b (3*N)
  right : Apart y d b (3*N)
  target : Apart z d b (3*N)

theorem Tables.change (h : Tables m H W x y z g X Y Z) (lo : 80 ≤ b)
    (no : Separate x y z (2^n) b N)
    (save : ∀ j, 40 ≤ j → j < b ∨ b+3*N ≤ j → t j = m j) :
    Tables t H W x y z g X Y Z := by
  obtain ⟨p,q,r,k,lx,ly,lz,dx,dy,dz,f,g',h⟩ := h
  obtain ⟨u,v,w⟩ := no
  unfold Apart at u v w
  exact ⟨(save _ (by decide) (by omega)).trans p,(save _ (by decide) (by omega)).trans q,
    (save _ (by decide) (by omega)).trans r,(save _ (by decide) (by omega)).trans k,
    lx,ly,lz,dx,dy,dz,fun i => (save _ (by omega) (by omega)).trans (f i),
    fun i => (save _ (by omega) (by omega)).trans (g' i),
    fun i => (save _ (by omega) (by omega)).trans (h i)⟩

theorem LabelsAt.change (h : LabelsAt m a xs)
    (same : ∀ j, a ≤ j → j < a+2*xs.length → t j = m j) : LabelsAt t a xs :=
  OrderK.tape_congr h (by rwa [List.length_map])

structure StateAt (m : Mem) (a b r : Nat) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  src : m 20 = a
  dst : m 21 = b
  len : m 22 = r

def Keep (b N : Nat) (m t : Mem) :=
  ∀ j, j < 13 ∨ 22 < j → j < b ∨ b+3*N ≤ j → t j = m j

end MSSC.RAM.Flow.GatherK
