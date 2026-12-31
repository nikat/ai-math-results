import MSSC.GridSpec
import MSSC.GridFactors
import MSSC.GridProjection
import MSSC.GridSeparate

/-! Ordinary rows have a zero contribution to the tensor index
from the first list. All its address contributions can be nonzero. -/
namespace MSSC.RAM.Flow.GridK
open Covering Covering.Bundle Kron FuseK DonorK

variable {n w m : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i : Nat)
    (l : Join.Label n) (γ : Mask.Addr (p.stage i).D.bits)
    (loc : Fin (m/1+1) → Fin w → Option (Fin n))
variable {a b z x H W L q : Nat} {st : Mem}

def partRow (E : Index n) : Nat × Nat :=
  ((index (paired (packWord onePos 0 (emptyWord m)) (pack loc E))).val,E.val)

def partBase (u : Mask.Addr (p.stage i).D.bits) : Nat × Nat :=
  (0,132*2^n + (mask (fun j =>
     p.field j && pivotBit (p.stage i).D (Mask.translate γ u) l j)).val)

def lhs (u : Mask.Addr (p.stage i).D.bits) (E : Index n) : Raw 1 m w (m/1+1) :=
  (emptyWord m,pack loc E,AxisK.X β k f g h p.plan.r
    (joinMask p.field (pivotBit (p.stage i).D (Mask.translate γ u) l) E),1)

def rhs (_ : Unit) (E : Index n) : Raw 1 m w (m/1+1) :=
  (emptyWord m,pack loc E,AxisK.Y β k f g h p.plan.r E,1)

abbrev unitInputs :=
  scalar p i l γ loc (leftWeight p) (rightWeight p) m

abbrev suffixes := suffixList p.field loc (leftWeight p)

def leftRaw := (prefixList p i l γ).flatMap fun u =>
  (suffixes p loc).map (lhs p β k f g h i l γ loc u)

def rightRaw := (unitInputs p i l γ loc).ys.map (rhs p β k f g h loc ())

theorem leftRaw_perm (support : ∀ q ∈ p.plan.checks, ∀ j ∈ q.positions, p.field j = true)
    (all : Ordinary loc p.field) :
    let P := unitInputs p i l γ loc
    (leftRaw p β k f g h i l γ loc).Perm (P.xs.map (P.X (AxisK.X β k f g h p.plan.r))) := by
  let P := unitInputs p i l γ loc
  have perm := (factor_left p i l γ loc (leftWeight p) (rightWeight p) m support all).map
    (P.X (AxisK.X β k f g h p.plan.r))
  apply List.Perm.trans _ perm
  apply List.Perm.of_eq
  simp only [leftRaw,List.map_flatMap,List.map_map,Function.comp_def,Inputs.X,
    P,scalar,joinMask_pack p.field _ _ all,suffixes]
  rfl

theorem rightRaw_eq :
    let P := unitInputs p i l γ loc
    rightRaw p β k f g h i l γ loc = P.ys.map (P.Y (AxisK.Y β k f g h p.plan.r)) := rfl

end MSSC.RAM.Flow.GridK
