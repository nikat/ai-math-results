import MSSC.PackPassMark
import MSSC.PackRoundCloseRead

/-! A stage writes the selected filter followed by three signed
tables. The arrays are addressed from the current end of the heap. -/
namespace MSSC.Edition2.Dense.Pass
open Block Contraction FloorFilter FloorFilter.Packed RAM RAM.Flow

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S D : Scope I}
    {w : I → Pass p} {T R : I → Nat} {live : ∀ i, (w i).Flag}

def cells (w : I → Pass p) (i : I) := (w i).v.cellCount
def slab (w : I → Pass p) (R a : I → Nat) (i : I) :=
  a i + R i + cells w i
def age (w : I → Pass p) (T : I → Nat) (i : I) := cells w i + T i

def On (S : Scope I) (w : I → Pass p) (live : ∀ i, (w i).Flag) :=
  Read (S.pick (cells w)) (fun j => if live j.1 j.2 then 1 else 0)

def Table (S : Scope I) (w : I → Pass p) (live : ∀ i, (w i).Flag) (mode : Mode) :=
  Read (S.pick (cells w)) (fun j => (w j.1).table (live j.1) mode j.2)

theorem Table.grow {mode : Mode} (tab : Table S w live mode) (e : Extends S D id) :
    Table D w live mode :=
  Read.grow (v:=fun j : Cursor (cells w) => (w j.1).table (live j.1) mode j.2) tab (Mark.pick e _)

structure Ready (S : Scope I) (w : I → Pass p) (T R : I → Nat) (live : ∀ i, (w i).Flag) :
    Prop where
  data : Input S w T R
  on : On S w live
  code : Reads S (fun i => (w i).code (live i))
  base : Reads S S.h
  reg : ∀ i, 80 ≤ S.h i
  zero : ∀ i j, j < 80 → S.data i j = 0

theorem Input.prepare (h : Input S w T R) (on : On S w live)
    (base : Reads S S.h) (reg : ∀ i, 80 ≤ S.h i)
    (zero : ∀ i j, j < 80 → S.data i j = 0) :
    let top := fun i => slab w R S.h i + 1
    ∃ out, Mark S top (fun i => (w i).selectCost (T i)) out ∧
      Ready ((S.grow top).update out) w T R live := by
  let top := fun i => slab w R S.h i + 1
  have addr : Reads S top := ((base.add h.reserve).add h.cells).add (.const _ 1)
  have job := h.select (H:=top) (live:=live) on base reg zero (fun _ => Nat.lt_succ_self _)
  obtain ⟨out,cmd,frame,value⟩ := job.enter base
  have mark : Mark S top _ out := ⟨cmd,fun i => Nat.le_of_lt (job.room i),frame⟩
  refine ⟨out,mark,h.grow mark.ctx,Read.grow on (Mark.pick mark.ctx _),value,
    addr.grow mark.ctx,fun i => Nat.le_trans (reg i) (mark.up i),?_⟩
  intro i j hj
  exact (mark.ctx.data i j (Nat.lt_of_lt_of_le hj (reg i))).trans (zero i j hj)

namespace Ready
variable (a : Ready S w T R live)
include a

theorem grow (e : Extends S D id) (addr : Reads S D.h) :
    Ready D w T R live := by
  refine ⟨a.data.grow e,Read.grow a.on (Mark.pick e _),a.code.grow e,addr.grow e,
    fun i => Nat.le_trans (a.reg i) (e.high i),?_⟩
  intro i j hj
  exact (e.data i j (Nat.lt_of_lt_of_le hj (a.reg i))).trans (a.zero i j hj)

theorem table (mode : Mode) :
    let top := slab w R S.h
    ∃ out, Mark S top (age w T) out ∧
      Ready ((S.grow top).update out) w T R live ∧
      Table ((S.grow top).update out) w live mode := by
  have dest := a.base.add a.data.reserve
  have act := a.data.last_increment (live:=live) (gate:=fun _ _ => 1)
    (a.data.lanes (live:=live) a.code) mode (Read.literal _ 1)
    .cell .z a.base dest a.reg a.zero (fun _ => Nat.le_refl _)
  obtain ⟨out,cmd,frame,_,read⟩ := Increment.collect (H:=slab w R S.h)
    a.base dest a.data.cells a.reg a.zero (fun _ => Nat.le_add_right ..)
    (fun _ => Nat.le_refl _) act
  have mark : Mark S (slab w R S.h) (age w T) out :=
    ⟨cmd,fun _ => Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..),frame⟩
  exact ⟨out,mark,a.grow mark.ctx (dest.add a.data.cells),read⟩

end Ready
end MSSC.Edition2.Dense.Pass
