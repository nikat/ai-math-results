import DualColoring.BoundedRegisters
import DualColoring.BoundedTrace

/-!
# Register representation of the whole first-order machine

The arithmetic controller needs three physical words for its mode tag
and two registers. Its data heap is exactly the original scalar memory.
The representation lemmas concern layouts. A transition can keep these
registers live throughout an execution.
-/
namespace DualColoring.Uniform.Bounded.VM.Scalar.Controller
open Heap (Raw)
variable {w : Nat}

abbrev Aux (w : Nat) := Fin 3 → Word (w+2)

def encodeMode : Mode w → Aux w
  | .ready => fun _ => 0
  | .power j x => fun i => match i.val with
    | 0 => Raw.tag w 1
    | 1 => Raw.widen j
    | _ => Raw.widen x
  | .divide r => fun i => match i.val with
    | 0 => Raw.tag w 2
    | 1 => Raw.widen r.x
    | _ => Raw.widen r.count

def decodeMode (a : Aux w) : Mode w :=
  match (a 0).val with
  | 1 => .power (Registers.narrow (a 1)) (Registers.narrow (a 2))
  | 2 => .divide ⟨Registers.narrow (a 1),Registers.narrow (a 2)⟩
  | _ => .ready

theorem mode_eq (m : Mode w) : decodeMode (encodeMode m) = m := by
  cases m with
  | ready => rfl
  | power j x =>
    change Mode.power (Registers.narrow (Raw.widen j)) (Registers.narrow (Raw.widen x)) = _
    simp
  | divide r =>
    change Mode.divide ⟨Registers.narrow (Raw.widen r.x), Registers.narrow (Raw.widen r.count)⟩ = _
    simp

structure Image (c : Code true) (w : Nat) where
  raw : Raw w
  regs : Bank c w
  aux : Aux w

namespace Image

variable {c : Code true}

def pack (c : Code true) (s : Config w) : Image c w :=
  ⟨s.core.raw,Registers.encode c s.core,encodeMode s.mode⟩

def unpack (p : Image c w) : Config w :=
  ⟨readBank c p.raw p.regs,decodeMode p.aux⟩

theorem unpack_pack {s : Config w} (h : ControlOK c s.core) :
    (pack c s).unpack = s := by
  unfold pack unpack
  simp only [readBank_encode h,mode_eq]

/-- The runtime image contains only words, including the control stack.
The bank codec handles a program-dependent, constant number of records.
The data memory is passed through without traversal. -/
def advance (n k : Word w) (p : Image c w) : Image c w :=
  pack c (Controller.next n k p.unpack)

def drive (n k : Word w) : Image c w → Nat → Image c w
  | p, 0 => p
  | p, i+1 => drive n k (advance n k p) i

theorem drive_succ (n k : Word w) (p : Image c w) (i : Nat) :
    drive n k p (i+1) = advance n k (drive n k p i) := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih => exact ih _

theorem faithful (n k : Word w) (S : Memory w) (c : Code true) (x : Heap.Handle w)
    (hw : staticBound c < 2^w) (i : Nat) :
    let s : Config w := ⟨.enter S c x [],.ready⟩
    (drive n k (pack c s) i).unpack = execute n k i s := by
  let s : Config w := ⟨.enter S c x [],.ready⟩
  have succ (j : Nat) (u : Config w) :
      execute n k (j+1) u = next n k (execute n k j u) := by
    induction j generalizing u with
    | zero => rfl
    | succ j ih => exact ih _
  induction i with
  | zero => exact unpack_pack (every_step n k 0 S c x hw)
  | succ i ih =>
    change (drive n k (pack c s) (i+1)).unpack = execute n k (i+1) s
    rw [drive_succ,advance,ih,← succ]
    exact unpack_pack (every_step n k (i+1) S c x hw)

end Image
end DualColoring.Uniform.Bounded.VM.Scalar.Controller
