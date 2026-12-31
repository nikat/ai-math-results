import MSSC.PanelInput
import MSSC.PanelRight
import MSSC.PanelRoute

/-! The split-independent description fixes the layout, ordinary
tally and local quotas for both inputs. A realization supplies the
split and its action on the local coordinates. -/
namespace MSSC.RAM.Flow.PanelK
open Covering Covering.Bundle DonorK GridK MosaicK LetterK Kron

variable {n m s r d w i : Nat} {L : Spec s r} {p : Part n}

structure Design (n m d w : Nat) (L : Spec s r) where
  F : Fin n → Bool
  J : Index n
  slot : Fin m → Fin s → Fin n
  loc : Fin d → Fin w → Option (Fin n)
  layout : Layout F slot loc
  A : Nat
  B : Nat
  tail : Nat
  x : L.x = L.need + (s-L.h-tail)
  y : L.y = L.q+tail
  check : Quota.Part n
  supported : ∀ j ∈ check.positions, F j = true

namespace Design

variable (U : Design n m d w L)

structure Split (p : Part n) (i : Nat) where
  extend : ∀ j, U.F j = true → p.field j = true
  suffix : ∀ a k j, U.loc a k = some j → p.field j = false
  extract : Mask.Addr (p.stage i).D.bits → Fin m → Mask.Addr L.t
  split : Fin m → Fin r
  localField : ∀ j k, L.field (split j) k = p.field (U.slot j k)
  action : ∀ a j k, p.field (U.slot j k) = true →
    L.action (extract a j) (split j) k = (p.stage i).D.D a (U.slot j k)
  checks : p.plan.checks = U.check :: band p U.slot L.need
  second : Quota.Part n
  observed : ∀ j ∈ second.positions, U.F j = true
  right : p.plan.jp = second :: ⟨coords U.loc,U.B⟩ :: (band p U.slot L.q ++ rest p U.slot U.tail)
  target : Quota.Part n
  full : p.plan.tp = target :: ⟨coords U.loc,U.A+U.B⟩ ::
    (band p U.slot (L.need+L.q) ++ (List.finRange m).map fun j =>
      (⟨back p U.slot j,(back p U.slot j).length⟩ : Quota.Part n))

def ok (E : Index n) := decide (U.check.positions.countP (bitsOf E) = U.check.quota)

def groups (p : Part n) (i : Nat) := OrbitK.groups U.F (p.stage i).D U.J L.R m

def Agrees (l : Join.Label n) := ∀ j, U.F j = true → bitsOf U.J j = bitsOf l.2 j

variable {U} (S : U.Split p i) (g : List (Index n)) (hg : g ∈ U.groups p i)

def Split.frame : Frame L p i m d w where
  F := U.F
  J := U.J
  pool := g
  hp := hg
  ok := U.ok
  P := pieces U.F U.J U.slot U.loc U.A U.B L.x L.y U.layout
  slot := U.slot
  loc := U.loc
  off := U.layout.off
  extract := S.extract
  split := S.split

theorem Split.geometry : Geometry p i (S.frame g hg).input U.slot :=
  ⟨S.extend,U.layout.localOff,S.suffix,U.layout.cover⟩

include S in
theorem Split.valid (E : Index n) :
    (p.stage i).D.valid E = true ↔ U.ok (outerMask U.F E) = true ∧
      ∀ j, localCount p U.slot j E = L.need := by
  rw [donor p U.slot i L.need U.check S.checks E,ok,decide_eq_true_eq,
    count_eq (outerMask U.F E) E U.check.positions (by
      intro j hj
      rw [outerMask_bit,U.supported j hj,Bool.true_and])]

end Design
end MSSC.RAM.Flow.PanelK
