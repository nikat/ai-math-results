import MSSC.PackPassRecords
import MSSC.PackPassThin

/-! A complete stage on a real heap. It reads the current flags,
chooses its filter, emits the contribution and renews the flags.
The temporary interval can be reused at the next stage. -/
namespace MSSC.Edition2.Dense.Pass
open Block Contraction RAM RAM.Flow

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {w : I → Pass p} {T R dest H : I → Nat} {live : ∀ i, (w i).Flag}

def stageCost (w : I → Pass p) (T : I → Nat) (i : I) :=
  tableCost w T i + T i + cells w i

def need (R C : Nat) := 5*R + 6*C + 1

namespace Input
variable (h : Input S w T R)
include h

theorem run_stage (l : Leg)
    (area : Dense.Contraction.Array S dest (fun i => 2^(w i).v.n) H)
    (old : ∀ i, Stages.Stored (S.data i) (S.h i) (Pass.cells w i) (live i))
    (room : ∀ i, S.h i + need (R i) (Pass.cells w i) ≤ dest i) :
    ∃ out, Write (S.grow H) out (stageCost w T) ∧
      Effect S dest (fun i => 2^(w i).v.n) (fun i => (w i).term (live i) l) out ∧
      ∀ i, Stages.Stored (out i) (S.h i) (Pass.cells w i) ((w i).rest (live i)) := by
  let start := fun i => S.h i + Pass.cells w i
  let top := height w R start
  let D := S.grow start
  have low (i : I) : S.h i ≤ start i := Nat.le_add_right ..
  let ctx : Extends S D id := Extends.self low
  have first := area.start.add h.cells
  have addr : Reads S (srcAt w R start) := h.src_read first
  have high : Reads S top := addr.add h.cells
  have safe (i : I) : S.h i + Pass.cells w i ≤ srcAt w R start i := by
    simp only [srcAt,slab,start]
    omega
  have highRoom (i : I) : top i + R i ≤ dest i := by
    have x := room i
    unfold need at x
    simp only [top,height,srcAt,slab,start]
    omega
  have on : On D w live := Stages.read_live area.start h.cells old
  obtain ⟨out,mark,fresh,gate,stored⟩ := (h.grow ctx).records (live:=live)
    on (first.grow ctx) (fun i => Nat.le_trans (area.reg i) (low i)) area.init
  have saved : Mark S top (tableCost w T) out := mark.restrict low
  have step := fresh.final gate l (area.output.grow saved.ctx) highRoom
  exact Stages.finish (after:=fun i => (w i).rest (live i)) area h.cells addr high
    safe (fun _ => Nat.le_refl _) (fun i => Nat.le_trans (Nat.le_add_right ..) (highRoom i))
    saved.cmd saved.frame stored step

theorem step (live : ∀ i, (w i).Flag) (l : Leg)
    (room : ∀ i, S.h i + need (R i) (Pass.cells w i) ≤ dest i) :
    Stages.Step S (Pass.cells w) dest (fun i => 2^(w i).v.n) (stageCost w T)
      live (fun i => (w i).rest (live i)) (fun i => (w i).term (live i) l) := by
  intro J D q ctx H area old
  exact (h.grow ctx.toExtends).run_stage (live:=fun i => live (q i)) l area old
    (fun i => by rw [ctx.same]; exact room _)

end Input
end MSSC.Edition2.Dense.Pass
