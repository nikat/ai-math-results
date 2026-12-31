import MSSC.PackPassWorker

/-! The selector consumes candidate scans with no externally
chosen lane or search trace. The packed history is ready to use
in a single protected register. -/
namespace MSSC.Edition2.Dense.Pass
open Block Contraction FloorFilter FloorFilter.Packed

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {w : I → Pass p} {T R H : I → Nat} {live : ∀ i, (w i).Flag}

def code (w : Pass p) (live : w.Flag) :=
  Rounds.rcode w.v.n w.B (w.evaluator live) w.last

def selectCost (w : Pass p) (T : Nat) := Rounds.bill w.v.n (T+T)

namespace Input
variable (h : Input S w T R)
include h

theorem select (on : Read (S.pick (fun i => (w i).v.cellCount))
      (fun i => if live i.1 i.2 then 1 else 0))
    (base : Reads S S.h) (reg : ∀ i, 80 ≤ S.h i)
    (zero : ∀ i k, k < 80 → S.data i k = 0)
    (room : ∀ i, S.h i + R i + (w i).v.cellCount < H i) :
    Scratch S H (fun i => ↑((w i).code (live i))) (fun i => (w i).selectCost (T i)) :=
  Rounds.charged (f:=fun i => (w i).evaluator (live i)) (T:=fun i => T i+T i)
    h.pat.n h.pat.N h.size h.bnd (fun i => (w i).positive) base
    (fun i => by have := room i;omega) h.last h.limit (h.worker (live:=live) on base reg zero room)

theorem lanes (value : Reads S (fun i => (w i).code (live i))) :
    Packed.Input S (fun i => ((w i).selected (live i)).val) :=
  Rounds.result_input (f:=fun i => (w i).evaluator (live i)) h.pat.n h.pat.N h.size
    (fun i => (w i).positive) h.last h.limit value

theorem last_increment (lanes : Packed.Input S (fun i => ((w i).selected (live i)).val))
    (mode : Mode) {gate : I → Nat → Int}
    (flags : Read (S.pick (fun i => (w i).v.cellCount)) (fun i => gate i.1 i.2.val))
    (o : Output) (l : Leg) {dest : I → Nat} (base : Reads S S.h) (addr : Reads S dest)
    (reg : ∀ i, 80 ≤ S.h i) (zero : ∀ i k, k < 80 → S.data i k = 0)
    (room : ∀ i, S.h i + R i ≤ dest i) :
    Increment S dest (fun i => Back.size o (w i).v l) T
      (fun i => ((w i).trial ((w i).selected (live i)) mode (gate i)).corrected (w i).v o l) := by
  have job := h.work (Borrow.self S).toExtends h.last (fun _ => Nat.le_refl _)
    (h.trial (cs:=fun i => (w i).selected (live i)) (gate:=gate) lanes mode flags)
    (fun i => (w i).last_test _) o l base addr reg zero room
  apply job.congr
  intro i j
  change Trial.corrected ((w i).point (w i).last) _ _ _ _ = _
  rw [last_width]

end Input
end MSSC.Edition2.Dense.Pass
