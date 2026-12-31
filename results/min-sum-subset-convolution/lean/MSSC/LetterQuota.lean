import MSSC.LetterFrame

/-! Uniform local quotas determine the input weights and the layer
tests for a mixed tensor request. -/
namespace MSSC.RAM.Flow.LetterK.Frame
open Covering Covering.Bundle DonorK Kron MosaicK GridK

variable {n m s r d w i : Nat} {L : Spec s r} {p : Part n}

structure Counts (C : Frame L p i m d w) (l : Join.Label n) (A B tail : Nat) : Prop where
  split : ∀ j k, L.field (C.split j) k = p.field (C.slot j k)
  localJ : ∀ j, localCount p C.slot j l.2 = L.q
  action : ∀ a j k, p.field (C.slot j k) = true →
    L.action (C.extract a j) (C.split j) k = (p.stage i).D.D a (C.slot j k)
  x : L.x = L.need + (s-L.h-tail)
  y : L.y = L.q+tail
  donor : ∀ E, (p.stage i).D.valid E = true ↔ C.ok (outerMask C.F E) = true ∧
    ∀ j, localCount p C.slot j E = L.need
  tails : ∀ E, E ∈ C.P.tails ↔ innerMask C.F E = E ∧
    suffixWeight (pack C.loc E) = A ∧ ∀ j, population C.slot j E = L.x
  membership : ∀ y, (∀ j, p.field j = true → rightBit l y j) →
    (y ∈ C.P.right ↔ y ∈ p.plan.js)
  quota : ∀ y ∈ p.plan.js, ∀ j, tailCount p C.slot j y = tail
  right : ∀ y ∈ C.P.right, suffixWeight (pack C.loc y) = B ∧
    ∀ j, population C.slot j y = L.y

variable {C : Frame L p i m d w} {l : Join.Label n} {A B tail : Nat}

theorem Counts.fit (h : C.Counts l A B tail) : C.Match l :=
  ⟨h.split,h.localJ,h.action,fun E he => ((h.tails E).mp he).2.2,fun y hy => (h.right y hy).2⟩

theorem Counts.capacity_eq (h : C.Counts l A B tail) (j : Fin m) :
    capacity p C.slot j = s-L.h := by
  have slots : (fun k => p.field (C.slot j k)) = L.field (C.split j) :=
    (funext (h.split j)).symm
  change OrbitK.wt (fun k => !(p.field (C.slot j k))) = _
  rw [OrbitK.weight_complement,slots,L.uniform]

theorem Counts.layers (h : C.Counts l A B tail) :
    Layers p i C.input L.T C.slot l (C.output l) (fun E => C.ok E = true) A B
      (fun _ => tail) := by
  have need (j : Fin m) : (L.T.C (C.output l j)).need = L.need := by
    rw [C.output_eq l h.fit j]
  refine ⟨?_,?_,h.membership,fun y hy => (h.right y hy).1,h.quota⟩
  · intro E
    simp only [need]
    exact h.donor E
  · intro E
    simp only [need,h.capacity_eq,←h.x]
    exact h.tails E

end MSSC.RAM.Flow.LetterK.Frame
