import MSSC.MountImage

/-! A tape supplies all the data modified before a trial. The
length stored immediately before the tape is the logical write count. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle ScoreK BundleK SweepK CollectK

variable {n β k q i B j J I H W d x a b z count base : Nat} {f g h : Table n}
    {R S U : Nat → Prop} {v t : Mem} {p : Part n} {ps : List (Part n)}
    {xs : List Nat} {A : Plan n}

open LetterK PanelK PanelK.Design

variable {m s r w K N digit quota : Nat} {L : Spec s r}
    {D : Design n m (m/K+1) w L} {C : D.Split p i} {F : Series C quota}
    {Z : MosaicK.Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length)
      s r K N w digit}

def size (ps : List (Part n)) (xs : List Nat) :=
  2+(2*(ps.map fun p => p.keys.length).sum+13*ps.length+xs.length)

structure Tape (A : Plan n) (ps : List (Part n)) (i J B d x count base a b j H W : Nat)
    (xs : List Nat) (R : Nat → Prop) (v : Mem) : Prop where
  table : v (d-3) = b
  index : v (b+j) = a
  num : v (a-1) = size ps xs
  mid : d ≤ b
  sep : b+j < a-1
  read : QuotaK.Tape v a (pairs (A.state ps i J B d x count base xs))
  nd : ((A.state ps i J B d x count base xs).map Prod.fst).Nodup
  protect : ∀ l, l = 49 ∨ l = d-3 ∨ l = b+j ∨ a-1 ≤ l ∧ l < a+2*size ps xs → R l
  away : ∀ e ∈ A.state ps i J B d x count base xs, ¬R e.1
  low : d ≤ base
  high : base+xs.length ≤ a
  endAt : a+2*size ps xs ≤ x-10
  len : Data W (count : Int)
  last : Addr H W x

variable (s₀ : A.Setup ps i J B base β k q j H W d f g h R v)
    (tape : A.Tape ps i J B d x count base a b j H W xs R v)

include s₀ tape

theorem Setup.image (words : ∀ y ∈ xs, Data W (y : Int))
    (width : ∀ p ∈ ps, 2*n+2*(p.maps i).bits+7 ≤ W) :
    Stored H W d j a b R v (A.state ps i J B d x count base xs) := by
  apply s₀.stored tape.table tape.index tape.num tape.mid tape.sep tape.read _ tape.nd _
    tape.away tape.low tape.high tape.last tape.len words width
  · rw [s₀.state_length]
    exact tape.last.down (Nat.le_trans tape.endAt (Nat.sub_le ..))
  · rw [s₀.state_length]
    exact tape.protect

end MSSC.RAM.Flow.MountK.Plan
