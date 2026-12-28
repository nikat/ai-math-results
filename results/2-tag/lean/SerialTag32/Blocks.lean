import SerialTag32.Active
import SerialTag32.Erasure

/-! Whole physical blocks. Each bank lies in a gap of the clock.
For the current tick its selection is the complement of the clock
prefix immediately to its left. -/
namespace SerialTag32

abbrev Bits := List Bool

def foldX : Bool → Bits → Bool
  | p, [] => p
  | p, i :: u => foldX (p ^^ i) u

def prefixes : Bool → Bits → Bits
  | _, [] => []
  | p, i :: u => (p ^^ i) :: prefixes (p ^^ i) u

def toggled (q : Bool) (v : Bits) : Bits := v.map (· ^^ q)
def duplicate (v : Bits) : Bits := v.flatMap fun i => [i,i]
def ones (v : Bits) : Bits := v.filter id

def replaceBank (sel p q : Bool) (v : Bits) : Bits :=
  if sel then toggled (!q) (prefixes p v)
  else if p then
    if q then duplicate v else ones v
  else toggled q v

def marked (sel : Bool) (v : Bits) : List Item :=
  if sel then v.map Item.selected else v.map Item.passive

theorem pulse_bank (sel p : Bool) (v : Bits) (rest : List Item) :
    pulseEnd p (marked sel v ++ rest) =
    pulseEnd (if sel then foldX p v else p) rest := by
  induction v generalizing p with
  | nil => cases sel <;> simp [marked, foldX]
  | cons i v ih =>
    cases sel
    · simpa [marked, pulseEnd] using ih p
    · simpa [marked, pulseEnd, foldX] using ih (p ^^ i)

theorem update_bank (sel p q : Bool) (v : Bits) (rest : List Item) :
    update p q (marked sel v ++ rest) =
      (replaceBank sel p q v).map Cell.data ++
        update (if sel then foldX p v else p) q rest := by
  induction v generalizing p with
  | nil =>
    cases sel <;> cases p <;> cases q <;>
      simp [marked, foldX, replaceBank, prefixes, toggled, duplicate, ones]
  | cons i v ih =>
    cases sel <;> cases p <;> cases q <;> cases i <;>
      simp [marked, update, foldX, replaceBank, prefixes, toggled, duplicate,
        ones, passiveBits] at ih ⊢ <;> simp [ih]

theorem unmark_bank (sel : Bool) (v : Bits) (rest : List Item) :
    unmark (marked sel v ++ rest) = v.map Cell.data ++ unmark rest := by
  induction v with
  | nil => cases sel <;> simp [marked]
  | cons i v ih => cases sel <;> simp [marked, unmark] at ih ⊢ <;> exact ih

theorem clock_bank (p : Bool) (v : Bits) (cs : List Cell) :
    clockEnd p (v.map Cell.data ++ cs) = clockEnd p cs := by
  induction v <;> simp_all [clockEnd]

theorem align_bank (p : Bool) (v : Bits) (cs : List Cell) :
    align p (v.map Cell.data ++ cs) = marked (!p) v ++ align p cs := by
  induction v with
  | nil => simp [marked]
  | cons i v ih => cases p <;> simp [align, marked] at ih ⊢ <;> exact ih

inductive Line where
  | stop
  | clk (i : Bool) (tail : Line)
  | bank (v : Bits) (tail : Line)
  deriving Repr, DecidableEq

namespace Line

def cells : Line → List Cell
  | .stop => []
  | .clk i t => .clock i :: t.cells
  | .bank v t => v.map Cell.data ++ t.cells

def clock : Line → Bits
  | .stop => []
  | .clk i t => i :: t.clock
  | .bank _ t => t.clock

/-- Advance only the physical clock. -/
def shift (p : Bool) : Line → Line
  | .stop => .stop
  | .clk i t => .clk (p ^^ i) (shift (p ^^ i) t)
  | .bank v t => .bank v (shift p t)

def items (p : Bool) : Line → List Item
  | .stop => []
  | .clk i t => .clock i :: items i t
  | .bank v t => marked (!p) v ++ items p t

/-- These two recurrences operate on the already advanced clock. -/
def total (d p : Bool) : Line → Bool
  | .stop => p
  | .clk i t => total i p t
  | .bank v t => total d (if d then p else foldX p v) t

def fire (d p q : Bool) : Line → Line
  | .stop => .stop
  | .clk i t => .clk i (fire i p q t)
  | .bank v t => .bank (replaceBank (!d) p q v)
      (fire d (if d then p else foldX p v) q t)

theorem clock_shift (l : Line) (p : Bool) :
    (l.shift p).clock = prefixes p l.clock := by
  induction l generalizing p <;> simp [*,clock, shift, prefixes]

theorem clock_fire (l : Line) (d p q : Bool) : (l.fire d p q).clock = l.clock := by
  induction l generalizing d p <;> simp [*,clock, fire]

theorem clock_end (l : Line) (p : Bool) : clockEnd p l.cells = foldX p l.clock := by
  induction l generalizing p <;> simp [*,cells, clock, foldX, clockEnd, clock_bank]

theorem arrange (l : Line) (p : Bool) : align p l.cells = (l.shift p).items p := by
  induction l generalizing p <;> simp [*,cells, align, items, shift, align_bank]

theorem unchanged (l : Line) (d : Bool) : unmark (l.items d) = l.cells := by
  induction l generalizing d <;> simp [*,cells, items, unmark, unmark_bank]

theorem total_bits (l : Line) (d p : Bool) : pulseEnd p (l.items d) = l.total d p := by
  induction l generalizing d p with
  | stop => rfl
  | clk i t ih => simp [items, total, pulseEnd, ih]
  | bank v t ih => cases d <;> simp [items, pulse_bank, total, ih]

theorem fire_bits (l : Line) (d p q : Bool) :
    update p q (l.items d) = (l.fire d p q).cells := by
  induction l generalizing d p with
  | stop => rfl
  | clk i t ih => simp [items, fire, update, ih, cells]
  | bank v t ih => cases d <;> simp [items, update_bank, fire, ih, cells]

end Line
end SerialTag32
