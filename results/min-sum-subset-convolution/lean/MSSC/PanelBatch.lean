import MSSC.PanelFamily

/-! Bind the group of rows to the record of a physical call.
Both unused padding words are constant zero. -/
namespace MSSC.RAM.Flow.PanelK
open Covering Covering.Bundle DonorK GridK MosaicK LetterK Kron

variable {n m s r d w i : Nat} {L : Spec s r} {p : Part n}

namespace Design

variable {K J digit : Nat} {U : Design n m (m/K+1) w L} {S : U.Split p i}

structure Ports where
  startAt : Nat
  a₁ : Nat
  b₁ : Nat
  z₁ : Nat
  a₂ : Nat
  b₂ : Nat
  z₂ : Nat

namespace Family
variable (Y : Family S) (g : List (Index n)) (hg : g ∈ U.groups p i)
    (ports : Ports)

private def zeros (a : Nat) (ha : 0 < a) (k w d : Nat) : Word (a^k*2^w) d :=
  fun _ => ⟨0,Nat.mul_pos (Nat.pow_pos ha) (Nat.two_pow_pos _)⟩

def batch : Batch n (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s w K where
  m := m
  t := (p.stage i).D.bits
  C := (S.frame g hg).input
  slot := U.slot
  A := U.A
  B := U.B
  parts := Y.parts
  labels := Y.labels g
  z := Y.word g
  startAt := ports.startAt
  a₁ := ports.a₁
  b₁ := ports.b₁
  z₁ := ports.z₁
  a₂ := ports.a₂
  b₂ := ports.b₂
  z₂ := ports.z₂
  pad₁ := zeros _ (Nat.mul_pos (Nat.mul_pos L.rows (Nat.two_pow_pos _)) L.xs_pos) _ _ _
  pad₂ := zeros _ L.ys_pos _ _ _

def tasks (ptr : List (Index n) → Ports) :=
  (U.groups p i).attach.map fun pool => Y.batch pool.val pool.property (ptr pool.val)

theorem tasks_length (ptr : List (Index n) → Ports) :
    (Y.tasks ptr).length = (U.groups p i).length := by
  rw [tasks,List.length_map,List.length_attach]

theorem tasks_perm (ptr : List (Index n) → Ports) :
    ((Y.tasks ptr).flatMap fun P => P.parts.flatMap fun q =>
       (P.labels q).map (Prod.mk q)).Perm
      (Y.parts.flatMap fun q => (Y.xs q).map (Prod.mk q)) := by
  rw [tasks,List.flatMap_map]
  have eq := Y.cover
  let f := fun g => Y.parts.flatMap fun q => (Y.labels g q).map (Prod.mk q)
  change ((U.groups p i).attach.flatMap fun g => f g.val).Perm _
  rw [←List.flatMap_map (f:=Subtype.val) (g:=f)]
  simp only [List.attach_map_subtype_val]
  exact eq

end Family
end Design
end MSSC.RAM.Flow.PanelK
