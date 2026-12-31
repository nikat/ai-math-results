import MSSC.LetterRequest
import MSSC.LetterLift

/-! A fixed input description for one split. The output request
uses the split and the target but the two input lists are held fixed. -/
namespace MSSC.RAM.Flow.LetterK
open Covering Covering.Bundle DonorK Kron MosaicK GridK

variable {n m s r d w : Nat}

variable (L : Spec s r) (p : Part n) (i : Nat)

structure Frame (m d w : Nat) where
  F : Fin n → Bool
  J : Index n
  pool : List (Index n)
  hp : pool ∈ OrbitK.groups F (p.stage i).D J L.R m
  ok : Index n → Bool
  P : OrbitK.Pieces n F J
  slot : Fin m → Fin s → Fin n
  loc : Fin d → Fin w → Option (Fin n)
  off : ∀ i k j, loc i k = some j → F j = false
  extract : Mask.Addr (p.stage i).D.bits → Fin m → Mask.Addr L.t
  split : Fin m → Fin r

namespace Frame

variable {L p i} (C : Frame L p i m d w)

def label (B : Index n) (a : Mask.Addr (p.stage i).D.bits) (j : Fin m) :=
  pairFin (L.digit m C.pool B j) (address L.t (C.extract a j))

def input := OrbitK.batchCode p i C.F C.J L.R C.pool C.hp C.ok C.P C.label
  (L.first C.slot) (L.second C.slot) C.loc C.off

def shift (l : Join.Label n) := OrbitK.shiftFor C.F (p.stage i).D C.J l

def key (l : Join.Label n) := base C.F (p.stage i).D (C.shift l) l

def output (l : Join.Label n) := L.request (p.stage i).D C.slot C.split l (C.shift l)
  (L.digit m C.pool (C.key l))

theorem size : C.pool.length ≤ L.R^m :=
  OrbitK.pool_size _ _ (Nat.pow_pos L.rows) _ C.hp

theorem encoding (B : Index n) (hB : B ∈ C.pool) (a : Mask.Addr (p.stage i).D.bits)
    (E : Index n) (j : Fin m) :
    (L.T.A (pairFin (C.label B a j) (L.first C.slot E j))).row =
      OrbitK.tag L.R m C.pool B j :=
  (left_row L.R L.t L.action L.xs _ _ _).trans (L.digit_val _ _ C.size _ hB j)

theorem rows : Rows p i C.input L.T C.J C.pool (OrbitK.tag L.R m C.pool)
    (fun E => C.ok E = true) :=
  OrbitK.batch_rows p i C.F C.J L.R L.rows C.pool C.hp C.ok C.P C.label
    (L.first C.slot) (L.second C.slot) C.loc C.off L.T C.encoding

variable (l : Join.Label n)

structure Match : Prop where
  split : ∀ j k, L.field (C.split j) k = p.field (C.slot j k)
  localJ : ∀ j, localCount p C.slot j l.2 = L.q
  action : ∀ a j k, p.field (C.slot j k) = true →
    L.action (C.extract a j) (C.split j) k = (p.stage i).D.D a (C.slot j k)
  first : ∀ E ∈ C.P.tails, ∀ j, population C.slot j E = L.x
  second : ∀ y ∈ C.P.right, ∀ j, population C.slot j y = L.y

theorem output_eq (fit : C.Match l) (j : Fin m) :
    L.T.C (C.output l j) =
      ⟨(L.digit m C.pool (C.key l) j).val,C.split j,L.field (C.split j),
        bitsOf (L.pb (p.stage i).D C.slot C.split l (C.shift l) j),
        bitsOf (L.jb C.slot C.split l j),L.need⟩ :=
  L.request_eq _ _ _ _ _ _ p (fit.split j) (fit.localJ j) _

end Frame
end MSSC.RAM.Flow.LetterK
