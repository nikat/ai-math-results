import MSSC.Convolution
import MSSC.Cost

/-!
A deterministic random-access model with signed integer cells. All operands
naming registers and branch targets are literals of one finite program.
The width is a running upper bound for data and addresses. We charge
quadratic time in that width per step and use a high-water space bound.
-/
namespace MSSC
namespace RAM

inductive Op where
  | literal (dst : Nat) (value : Int)
  | add (dst a b : Nat)
  | sub (dst a b : Nat)
  | mul (dst a b : Nat)
  | div (dst a b : Nat)
  | load (dst addr : Nat)
  | store (addr src : Nat)
  | jumpLE (src target : Nat)
  | stop

abbrev Program := List Op

structure State where
  mem : Nat → Int
  pc : Nat
  high : Nat
  width : Nat
  elapsed : Nat
  halted : Bool

def initial (n β : Nat) (f g : Table n) : State where
  mem i := if i = 0 then n else if i = 1 then β else
    if h : i - 2 < 2^n then f ⟨i - 2, h⟩ else
    if h : i - 2 - 2^n < 2^n then g ⟨i - 2 - 2^n, h⟩ else 0
  pc := 0
  high := 2 + 3 * 2^n
  width := n + β + 10
  elapsed := 0
  halted := false

def output (n : Nat) (s : State) : Table n :=
  fun i => s.mem (2 + 2 * 2^n + i.val)

def space (s : State) : Nat := s.high * s.width

def touch (s : State) (i : Nat) : State :=
  { s with high := max s.high (i+1), width := max s.width (i.log2 + 2) }

def put (s : State) (i : Nat) (v : Int) : State :=
  let t := touch s i
  { t with mem := fun j => if j = i then v else s.mem j
           width := max t.width (v.natAbs.log2 + 2) }

def execute (s : State) (op : Op) : State :=
  let t := { s with pc := s.pc + 1 }
  match op with
  | .literal i v => put t i v
  | .add i j k => put (touch (touch t j) k) i (s.mem j + s.mem k)
  | .sub i j k => put (touch (touch t j) k) i (s.mem j - s.mem k)
  | .mul i j k => put (touch (touch t j) k) i (s.mem j * s.mem k)
  | .div i j k => put (touch (touch t j) k) i (s.mem j / s.mem k)
  | .load i j => put (touch (touch t j) (s.mem j).toNat) i (s.mem (s.mem j).toNat)
  | .store i j => put (touch (touch t i) j) (s.mem i).toNat (s.mem j)
  | .jumpLE i dest => { touch t i with pc := if s.mem i ≤ 0 then dest else t.pc }
  | .stop => { s with halted := true }

def step (p : Program) (s : State) : State :=
  if s.halted then s else
    let t := execute s (p.getD s.pc .stop)
    { t with elapsed := s.elapsed + t.width ^ 2 }

def run (p : Program) (s : State) : Nat → State
  | 0 => s
  | k+1 => step p (run p s k)
end RAM

open RAM

/-- Open end-to-end statement. The program and both constants precede
every input quantifier. Fractions are cleared by multiplication. -/
def MainClaim : Prop :=
  ∃ (p : Program) (C d : Nat), ∀ (n β : Nat) (f g : Table n),
    Bounded β f → Bounded β g → ∃ steps : Nat,
      let t := run p (initial n β f g) steps
      t.halted = true ∧ Convolution f g (output n t) ∧
      t.elapsed * 100000 ^ n ≤ C * (n+β+2)^d * 279823 ^ n ∧
      space t * 1000 ^ n ≤ C * (n+β+2)^d * 2588 ^ n

/-- Remaining implementation and cost obligation. Cells and flags are
mathematical witnesses for the output and need not be stored together. -/
def MixedBackend : Prop :=
  ∃ (p : Program) (d K : Nat), ∀ (n β : Nat) (f g : Table n),
    Bounded β f → Bounded β g → ∃ (steps : Nat) (z o : Flags n) (loss : Nat),
      let t := run p (initial n β f g) steps
      t.halted = true ∧ output n t = recover β z o ∧ Certified β f g z o ∧
      loss * 3000000 ≤ n + K ∧
      t.elapsed ≤ (n+β+2)^d * 2^(1484514*n/1000000 + loss) ∧
      space t ≤ (n+β+2)^d * 2^(1371800*n/1000000 + loss)

/-- Conditional reduction. No inhabitant of MixedBackend is assumed globally. -/
theorem main_of_backend : MixedBackend → MainClaim := by
  rintro ⟨p, d, K, works⟩
  refine ⟨p, 2^K, d, ?_⟩
  intro n β f g hf hg
  obtain ⟨steps, z, o, loss, halt, eq, ev, small, timeCap, spaceCap⟩ :=
    works n β f g hf hg
  refine ⟨steps, halt, ?_, ?_⟩
  · rw [eq]
    exact certifiedConvolution hf hg ev
  · rw [Nat.mul_comm (2^K) ((n+β+2)^d)]
    exact absorb small timeCap spaceCap

end MSSC
