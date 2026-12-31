import MSSC.PackPassFlags

/-! Assemble the table commands. The returned flag block is
disjoint from the old one, the filter and the three tables. -/
namespace MSSC.Edition2.Dense.Pass
open Block Contraction FloorFilter FloorFilter.Packed RAM RAM.Flow

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {w : I → Pass p} {T R : I → Nat} {live : ∀ i, (w i).Flag}

def srcAt (w : I → Pass p) (R start : I → Nat) :=
  slab w R (slab w R (slab w R (fun i => slab w R start i + 1)))

def height (w : I → Pass p) (R start : I → Nat) (i : I) :=
  srcAt w R start i + cells w i

def tableCost (w : I → Pass p) (T : I → Nat) (i : I) :=
  (w i).selectCost (T i) + age w T i + age w T i + age w T i + cells w i

namespace Input
variable (h : Input S w T R)
include h

theorem records (on : On S w live) (base : Reads S S.h) (reg : ∀ i, 80 ≤ S.h i)
    (zero : ∀ i j, j < 80 → S.data i j = 0) :
    let top := height w R S.h
    ∃ out, Mark S top (tableCost w T) out ∧
      Ready ((S.grow top).update out) w T R live ∧
      Gate ((S.grow top).update out) w live ∧
      ∀ i, Stages.Stored (out i) (srcAt w R S.h i) (Pass.cells w i) ((w i).rest (live i)) := by
  obtain ⟨_,m0,r0⟩ := h.prepare on base reg zero
  obtain ⟨_,m1,r1,c⟩ := r0.table .count
  obtain ⟨_,m2,r2,x⟩ := r1.table .first
  obtain ⟨_,m3,r3,y⟩ := r2.table .second
  obtain ⟨out,m4,r4,gate,store⟩ := r3.commit
    ((c.grow m2.ctx).grow m3.ctx) (x.grow m3.ctx) y
  exact ⟨out,(((m0.next m1).next m2).next m3).next m4,r4,gate,store⟩

theorem slab_read {a : I → Nat} (addr : Reads S a) :
    Reads S (slab w R a) := (addr.add h.reserve).add h.cells

theorem src_read {a : I → Nat} (addr : Reads S a) :
    Reads S (srcAt w R a) :=
  h.slab_read (h.slab_read (h.slab_read ((h.slab_read addr).add (.const _ 1))))

end Input

theorem Ready.final (a : Ready S w T R live) (gate : Gate S w live)
    (l : Leg) {dest : I → Nat} (addr : Reads S dest)
    (room : ∀ i, S.h i+R i ≤ dest i) :
    Increment S dest (fun i => 2^(w i).v.n) T (fun i => (w i).term (live i) l) :=
  a.data.last_increment (live:=live) (gate:=fun i => (w i).gate (live i))
    (a.data.lanes (live:=live) a.code) .final gate .union l a.base addr
    a.reg a.zero room

end MSSC.Edition2.Dense.Pass
