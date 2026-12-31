import MSSC.PackPassTables

/-! Write the next flag array before changing any live flags.
The contribution of the current stage still uses the old array. -/
namespace MSSC.Edition2.Dense.Pass
open Block Contraction FloorFilter FloorFilter.Packed RAM RAM.Flow

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {w : I → Pass p} {T R : I → Nat} {live : ∀ i, (w i).Flag}

def Gate (S : Scope I) (w : I → Pass p) (live : ∀ i, (w i).Flag) :=
  Read (S.pick (cells w)) (fun j => (w j.1).gate (live j.1) j.2.val)

def flagWord (w : Pass p) (live : w.Flag) (j : Nat) : Int :=
  if h : j < w.v.cellCount then (if w.rest live ⟨j,h⟩ then 1 else 0) else 0

namespace Ready
variable (a : Ready S w T R live)
include a

theorem target :
    Read (S.pick (cells w)) (fun j => (w j.1).target j.2) := by
  let ctx := View.pick S (cells w)
  have mask := (a.data.pat.view ctx).read_T (S:=S.pick (cells w)) (v:=fun j => (w j.1).v) (c:=Sigma.snd)
    (a.data.second.view ctx) a.data.cells.index
  exact (a.data.Z ctx mask (fun j => (w j.1).v.T_lt j.2)).1

theorem flags (cnt : Table S w live .count) (first : Table S w live .first)
    (second : Table S w live .second) :
    Gate S w live ∧ Read (S.pick (cells w))
      (fun j => (w j.1).flagWord (live j.1) j.2.val) := by
  let C := fun j : Cursor (cells w) => (w j.1).v.cellCount
  let arr := fun u (j : Cursor (cells w)) => (w j.1).table (live j.1) u
  have close := Rounds.read_closed (C:=C) (c:=Sigma.snd) (live:=fun j => live j.1)
    (N:=arr .count) (X:=arr .first) (Y:=arr .second) (Z:=fun j => (w j.1).target)
    a.on cnt first second a.target
  have next := Rounds.read_nextLive (C:=C) (c:=Sigma.snd) (live:=fun j => live j.1)
    (N:=arr .count) (X:=arr .first) (Y:=arr .second) (Z:=fun j => (w j.1).target)
    a.on cnt first second a.target
  refine ⟨?_,next.congr ?_⟩
  case refine_2 =>
    intro j
    unfold flagWord
    rw [dite_eq_left (show j.2.val < (w j.1).v.cellCount from j.2.isLt)];rfl
  unfold Gate
  apply close.congr
  intro j
  unfold gate
  rw [dite_eq_left (show j.2.val < (w j.1).v.cellCount from j.2.isLt)];rfl

theorem commit (cnt : Table S w live .count) (first : Table S w live .first)
    (second : Table S w live .second) :
    let top := fun i => S.h i + cells w i
    ∃ out, Mark S top (cells w) out ∧
      Ready ((S.grow top).update out) w T R live ∧
      Gate ((S.grow top).update out) w live ∧
      ∀ i, Stages.Stored (out i) (S.h i) (cells w i) ((w i).rest (live i)) := by
  obtain ⟨gate,next⟩ := a.flags cnt first second
  let top := fun i => S.h i + cells w i
  let out := fun i => region (S.data i) (S.h i) (cells w i) ((w i).flagWord (live i))
  have e : Extends S (S.grow top) id := Extends.self (fun _ => Nat.le_add_right ..)
  have cmd : Write (S.grow top) out (cells w) :=
    Write.generate (f:=fun i => (w i).flagWord (live i)) e a.base a.data.cells
      (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _) next
  have mark : Mark S top (cells w) out := by
    refine ⟨cmd,e.high,?_⟩
    intro i j hj
    unfold top at hj
    exact ite_eq_right (by omega)
  refine ⟨out,mark,a.grow mark.ctx (a.base.add a.data.cells),?_,?_⟩
  · unfold Gate at *
    exact gate.grow (Mark.pick mark.ctx _)
  · intro i j
    exact (region_at _ _ _ j.isLt).trans (dite_eq_left j.isLt)

end Ready
end MSSC.Edition2.Dense.Pass
