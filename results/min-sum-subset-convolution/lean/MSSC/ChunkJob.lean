import MSSC.ChunkGuard
import MSSC.MountLinked

/-! The running balance pays for the reports on the tape and all
those still to be generated. Discharging only a prefix of the tape
never requires a signed quotient. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK

variable {n H W d y a M w cap ans D G C : Nat} {m t : Mem}
    {xs ys zs ds : List OrderK.Report}

structure Job (n : Nat) where
  s : Plan n
  F : Fin n → Bool
  opened : Join.Label n → Bool
  pay : Join.Label n → Nat
  ls : List (Join.Label n)
  a : Nat
  M : Nat
  w : Nat
  cap : Nat
  ans : Nat
  d : Nat

namespace Job
variable {P : Job n}

def L (P : Job n) := P.ls.length
def q (P : Job n) := tags n P.a P.M P.L
def r (P : Job n) := PayK.payLabels n P.a P.M P.L
def u (P : Job n) := PayK.payWeights P.a P.M P.L
def start (P : Job n) := P.r+2*P.L
def span (P : Job n) := 14*(P.L+2^n)+4*P.L+8
def fee (P : Job n) := rate n P.w+44
def credit (P : Job n) (m : Mem) := P.fee*((m 55).toNat-P.q).div 2
def bill (P : Job n) (xs : List OrderK.Report) :=
  (xs.map (costTag P.F P.opened P.pay)).sum

def valid (P : Job n) (z : OrderK.Report) :=
  tagLabel P.F z ∈ P.s.cellKeys P.F ∧
    ∃ T J : Index n, z = ((T.val : Int)+1,-(J.val : Int))

structure Sound (P : Job n) (H W : Nat) : Prop where
  keys : P.ls.Perm ((P.s.cellKeys P.F).filter P.opened)
  pos : ∀ l, 0 < P.pay l
  bound : ∀ l, P.pay l ≤ 2^P.w
  large : 2*n ≤ P.w
  width : P.w+7 ≤ W
  dc : Data W (P.cap : Int)
  masks : 0 < P.M
  low : 135*2^n ≤ P.a
  room : PayK.reservedLimit n P.a P.M P.L (storage n P.L) ≤ P.d-6
  last : Addr H W P.d

structure Fixed (P : Job n) (W : Nat) (m : Mem) : Prop where
  dim : m 0 = n
  axis : Data W (m 32)
  x : m 40 = ↑(132*2^n : Nat)
  y : m 41 = ↑(133*2^n : Nat)
  mod : Data W (m 46)
  base : m 49 = P.d
  cap : m (P.d-6) = P.cap
  raw : OrderK.Raw m (P.a+P.M) (P.ls.map fun l => (cellIndex l,0,(P.pay l : Int)))

def header (P : Job n) (m : Mem) (D : Nat) :=
  PayK.Header m P.q P.a P.M P.u P.L P.w P.r D (mask P.F).val

structure Balance (P : Job n) (W : Nat) (D : Nat) (xs ys : List OrderK.Report) : Prop where
  good : ∀ z ∈ xs ++ ys, P.valid z
  eq : D = P.M*P.ans + P.bill xs + P.bill ys
  fit : Data W (D : Int)

structure Current (P : Job n) (W : Nat) (m : Mem) (D : Nat) (xs ys : List OrderK.Report) :
    Prop where
  fixed : P.Fixed W m
  data : P.header m D
  dst : m 55 = ↑(P.q+2*xs.length : Nat)
  tape : OrderK.PairsTape m P.q xs
  balance : P.Balance W D xs ys

def Pending (P : Job n) (W : Nat) (m : Mem) (ys : List OrderK.Report) :=
  ∃ D xs, P.Current W m D xs ys ∧ xs.length ≤ P.L

theorem bill_append (P : Job n) (xs ys : List OrderK.Report) :
    P.bill (xs ++ ys) = P.bill xs + P.bill ys := by
  rw [bill,List.map_append,List.sum_append]; rfl

theorem bill_perm (P : Job n) (perm : xs.Perm ys) :
    P.bill xs = P.bill ys := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [bill,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]
  | swap => simp only [bill,List.map_cons,List.sum_cons]; omega
  | trans _ _ ih ij => exact ih.trans ij

theorem Pending.perm (pending : P.Pending W m xs) (perm : xs.Perm ys) : P.Pending W m ys := by
  obtain ⟨D,zs,cur,small⟩ := pending
  refine ⟨D,zs,⟨cur.fixed,cur.data,cur.dst,cur.tape,?_,?_,cur.balance.fit⟩,small⟩
  · exact fun _ h => cur.balance.good _ ((perm.append_left zs).mem_iff.mpr h)
  · rw [← P.bill_perm perm]
    exact cur.balance.eq

theorem Current.credit (cur : P.Current W m D xs ys) : P.credit m = P.fee*xs.length := by
  rw [Job.credit,cur.dst,Int.toNat_natCast,Nat.add_sub_cancel_left]
  congr 1
  change 2*xs.length/2 = _
  omega

end Job
end MSSC.RAM.Flow.ChunkK
