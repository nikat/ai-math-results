import MSSC.DonorMatch
import MSSC.DonorPairs

/-! The tensor inputs are lists of distinct full records. The index
maps may collide. The signed coefficients are tested before summing. -/
namespace MSSC.RAM.Flow.DonorK
open Covering Covering.Bundle Mixed ExactFilter

variable {n : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i V : Nat)
    (l : Join.Label n) (γ : Mask.Addr (p.stage i).D.bits)

open Kron FuseK
variable {a b c w d m : Nat}

structure Inputs (D : MapSpec n) (a b w d m : Nat) where
  xs : List (Source D)
  ys : List (Index n)
  A : Source D → Word a m
  B : Index n → Word b m
  U : Source D → Word (2^w) d
  W : Index n → Word (2^w) d
  left : xs.Nodup
  right : ys.Nodup

variable {D : MapSpec n} (P : Inputs (p.stage i).D a b w d m)
  (T : Tensor3 a b c) (z : Word c m) (o : Word (2^w) d)

def Inputs.X (S : Inputs D a b w d m) (f : Table n) (x : Source D) : Raw a m w d :=
  (S.A x,S.U x,f x.2,1)

def Inputs.Y (S : Inputs D a b w d m) (g : Table n) (y : Index n) : Raw b m w d :=
  (S.B y,S.W y,g y,1)

def Inputs.value (S : Inputs D a b w d m) (T : Tensor3 a b c)
    (z : Word c m) (o : Word (2^w) d) (x : Source D) (y : Index n) : Int :=
  if suffixDisjoint (S.U x) (S.W y) o then
    Tensor.product m (fun j => T (S.A x j) (S.B y j) (z j))
  else 0

structure Realizes : Prop where
  cover : ∀ x y, Matches p i l γ x y → x ∈ P.xs ∧ y ∈ P.ys
  yes : ∀ x ∈ P.xs, ∀ y ∈ P.ys, Matches p i l γ x y → P.value T z o x y = 1
  no : ∀ x ∈ P.xs, ∀ y ∈ P.ys, ¬ Matches p i l γ x y → P.value T z o x y = 0

theorem pairs_perm (hl : l ∈ p.plan.cellKeys p.field)
    (cover : ∀ x y, Matches p i l γ x y → x ∈ P.xs ∧ y ∈ P.ys) :
    ((P.xs.flatMap fun x => P.ys.map (Prod.mk x)).filter (accept p i l γ)).Perm
      ((sources p i l γ).map (putPair p i l γ)) := by
  refine product_perm P.left P.right (sources_nodup ..) ?_ ?_
  · intro x _ y _ eq
    have fst := congrArg (fun t => t.1.1) eq
    have snd := congrArg Prod.snd eq
    exact Prod.ext fst snd
  · intro x y
    rw [←accept_source]
    constructor
    · exact fun h => h.2.2
    · intro h
      obtain ⟨hx,hy⟩ := cover x y ((accept_iff p i l γ hl x y).mp h)
      exact ⟨hx,hy,h⟩

def query :=
  rawSum V T (P.xs.map (P.X (AxisK.X β k f g h p.plan.r)))
    (P.ys.map (P.Y (AxisK.Y β k f g h p.plan.r))) z o (AxisK.Z β k f g h p.plan.r l.1)

theorem query_eq (hl : l ∈ p.plan.cellKeys p.field)
    (ok : Realizes p i l γ P T z o) :
    query p β k f g h i V l P T z o = ↑(denseCount p β k f g h i V l) := by
  rw [←sources_count p β k f g h i V l γ]
  apply rawSum_eq V T _ _ z o _ (pairs_perm p i l γ P hl ok.cover) _ (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  intro x hx y hy
  change P.value T z o x y = _
  split
  · exact ok.yes x hx y hy ((accept_iff p i l γ hl x y).mp ‹_›)
  · rename_i ne
    exact ok.no x hx y hy (fun h => ne ((accept_iff p i l γ hl x y).mpr h))

end MSSC.RAM.Flow.DonorK
