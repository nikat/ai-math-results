import DualColoring.RAM

/-!
# Indexed arithmetic RAM

Compile extensional banks into straight-line programs with explicit
natural-number addresses relative to the next free cell. Register i is
the cell i+1 positions below that address. Each instruction takes two
register reads or literal loads, one field operation and one fresh write.
Safety requires addresses to be in range at the time of each read.
The program and the output address are fixed for all scalar assignments.
-/

namespace DualColoring.RAM
open Lean.Grind

inductive Arg (F : Type)
  | reg (i : Nat)
  | lit (a : F)

structure Instr (F : Type) where
  a : Arg F
  b : Arg F
  mul : Bool

variable {Ω F : Type} {A B : Mem Ω F} {x : Ω → F} {c n : Nat}

def Arg.valid (n : Nat) : Arg F → Prop
  | .reg i => i < n
  | .lit _ => True

def Safe : Nat → List (Instr F) → Prop
  | _, [] => True
  | n, i :: code => i.a.valid n ∧ i.b.valid n ∧ Safe (n+1) code

theorem Safe.append {p q : List (Instr F)} (h : Safe n p)
    (h' : Safe (n+p.length) q) : Safe n (p ++ q) := by
  induction p generalizing n with
  | nil => exact h'
  | cons i p ih =>
    rw [Safe] at h
    refine ⟨h.1, h.2.1, ih h.2.2 ?_⟩
    rw [List.length_cons] at h'
    rwa [show n+1+p.length = n+(p.length+1) by omega]

variable [CommSemiring F]

def Arg.read (bank : List F) : Arg F → F
  | .reg i => bank[i]?.getD 0
  | .lit a => a

def step (bank : List F) (i : Instr F) : List F :=
  let a := i.a.read bank
  let b := i.b.read bank
  (if i.mul then a * b else a + b) :: bank

def exec (bank : List F) (code : List (Instr F)) : List F := code.foldl step bank

theorem exec_length (p : List (Instr F)) (bank : List F) :
    (exec bank p).length = bank.length + p.length := by
  induction p generalizing bank with
  | nil => rfl
  | cons i p ih =>
    change (exec (step bank i) p).length = _
    rw [ih, List.length_cons]
    simp only [step, List.length_cons]
    omega

theorem Mem.Has.arg (h : A.Has x) :
    ∃ a : Arg F, a.valid A.bank.length ∧
      ∀ w, a.read (A.bank.map (fun f => f w)) = x w := by
  rcases h with mem | ⟨a, rfl⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hi
    refine ⟨.reg i, lt, fun w => ?_⟩
    simp [Arg.read, hi]
  · exact ⟨.lit a, trivial, fun _ => rfl⟩

theorem Steps.compile (h : Steps A c B) :
    ∃ p : List (Instr F), p.length = c ∧ Safe A.bank.length p ∧
      B.bank.length = A.bank.length + c ∧
      ∀ w, exec (A.bank.map (fun f => f w)) p = B.bank.map (fun f => f w) := by
  induction h with
  | nil => exact ⟨[], rfl, trivial, rfl, fun _ => rfl⟩
  | @op A x y hx hy mul =>
    obtain ⟨a, ha, ea⟩ := hx.arg
    obtain ⟨b, hb, eb⟩ := hy.arg
    refine ⟨[⟨a,b,mul⟩], rfl, ⟨ha,hb,trivial⟩, rfl, fun w => ?_⟩
    simp only [exec, List.foldl_cons, List.foldl_nil, step, ea, eb, Mem.push, List.map_cons]
  | @cat A B C i j _ _ ih ik =>
    obtain ⟨p, lp, hp, bp, ep⟩ := ih
    obtain ⟨q, lq, hq, bq, eq⟩ := ik
    refine ⟨p ++ q, by rw [List.length_append, lp, lq],
      hp.append (by rw [lp, ← bp]; exact hq), by omega, fun w => ?_⟩
    unfold exec at *
    rw [List.foldl_append, ep, eq]

/-- An indexed program with one fixed output address. -/
theorem Build.program (h : Build A c (fun B => B.Has x)) :
    ∃ (p : List (Instr F)) (out : Arg F),
      p.length ≤ c ∧ Safe A.bank.length p ∧ out.valid (A.bank.length + p.length) ∧
      ∀ w, out.read (exec (A.bank.map (fun f => f w)) p) = x w := by
  obtain ⟨B, d, le, chain, final⟩ := h
  obtain ⟨p, lp, hp, bp, ep⟩ := chain.compile
  obtain ⟨o, ho, eo⟩ := final.arg
  refine ⟨p, o, by omega, hp, by rw [lp, ← bp]; exact ho, fun w => ?_⟩
  rw [ep, eo]

/-- Array semantics in physical address order. The next write is at the
old array size, and the oldest register has physical index zero. -/
def Arg.load (bank : Array F) : Arg F → F
  | .reg i => bank[bank.size - 1 - i]?.getD 0
  | .lit a => a

def write (bank : Array F) (i : Instr F) : Array F :=
  let a := i.a.load bank
  let b := i.b.load bank
  bank.push (if i.mul then a * b else a + b)

def runArray (bank : Array F) (code : List (Instr F)) : Array F :=
  code.foldl write bank

theorem Arg.load_eq {bank : List F} {a : Arg F} (ha : a.valid bank.length) :
    a.load bank.reverse.toArray = a.read bank := by
  cases a with
  | lit _ => rfl
  | reg i =>
    change i < bank.length at ha
    simp only [load, read, List.size_toArray, List.length_reverse, List.getElem?_toArray,
      List.getElem?_reverse (show bank.length - 1 - i < bank.length by omega),
      show bank.length - 1 - (bank.length - 1 - i) = i by omega]

theorem Safe.runArray_eq {bank : List F} {p : List (Instr F)} (h : Safe bank.length p) :
    runArray bank.reverse.toArray p = (exec bank p).reverse.toArray := by
  induction p generalizing bank with
  | nil => rfl
  | cons i p ih =>
    rw [Safe] at h
    have hw : write bank.reverse.toArray i = (step bank i).reverse.toArray := by
      apply Array.ext'
      simp [write, step, Arg.load_eq h.1, Arg.load_eq h.2.1]
    change runArray (write bank.reverse.toArray i) p = (exec (step bank i) p).reverse.toArray
    rw [hw]
    exact ih h.2.2

theorem Build.arrayProgram (h : Build A c (fun B => B.Has x)) :
    ∃ (p : List (Instr F)) (out : Arg F),
      p.length ≤ c ∧ Safe A.bank.length p ∧ out.valid (A.bank.length + p.length) ∧
      ∀ w, out.load (runArray (A.bank.map (fun f => f w)).reverse.toArray p) = x w := by
  obtain ⟨p, out, le, hp, ho, he⟩ := h.program
  refine ⟨p, out, le, hp, ho, fun w => ?_⟩
  let bank := A.bank.map (fun f => f w)
  have e : bank.length = A.bank.length := List.length_map _
  have hs : Safe bank.length p := by rwa [e]
  have hv : out.valid (exec bank p).length := by rwa [exec_length, e]
  rw [hs.runArray_eq, Arg.load_eq hv]
  exact he w

end DualColoring.RAM
