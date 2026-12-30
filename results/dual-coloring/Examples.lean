import DualColoring
import DualColoring.MachineExamples

/-! Executable smoke tests for the constructed field and the one-trial search.
Values on these tests are deterministic. Only the theorem uses sample counts. -/

namespace DualColoring.Examples

open Lean.Grind

def complete : Graph where
  adj i j := i != j
  symm _ _ := bne_comm
  loopless _ := by simp

def empty : Graph where
  adj _ _ := false
  symm _ _ := rfl
  loopless _ := rfl

/-- On four vertices the even and odd indices form the two sides of C4.
The two complement edges are disjoint, so gain two has a unique witness. -/
def cycleFour : Graph where
  adj i j := (i % 2) != (j % 2)
  symm _ _ := bne_comm
  loopless _ := by simp

def fromComplement (es : List Sieve.Edge) : Graph where
  adj i j := (i != j) && !(es.contains (i,j) || es.contains (j,i))
  symm i j := by rw [bne_comm, Bool.or_comm]
  loopless _ := by simp

def instanceOf (G : Graph) (n k : Nat) (h : k ≤ n) : Input :=
  ⟨G, List.range n, k, List.nodup_range, by simpa⟩

def ones (X : Input) : Bool :=
  X.run (List.replicate X.draws (1 : X.fieldData.carrier))

def zeros (X : Input) : Bool :=
  X.run (List.replicate X.draws (0 : X.fieldData.carrier))

def check (label : String) (b : Bool) : IO Unit := do
  if !b then throw (IO.userError label)
  IO.println s!"Passed {label}"

#eval check "empty input" (ones (instanceOf empty 0 0 (by decide)))
#eval check "peeling to rank zero" (ones (instanceOf empty 5 2 (by decide)))
#eval check "no color available" (!ones (instanceOf complete 1 1 (by decide)))
#eval check "complete graph" (!ones (instanceOf complete 4 2 (by decide)))
#eval check "two disjoint complement edges" (ones (instanceOf cycleFour 4 2 (by decide)))
#eval check "zero evaluation on a positive input" (!zeros (instanceOf cycleFour 4 2 (by decide)))

/-- The same obstruction that detects stale updates and incorrect replay in
the Python regression suite. Three savings are possible, four are not. -/
def replayCase := instanceOf (fromComplement
  [(0,1),(1,2),(1,3),(2,3),(4,5)]) 6 4 (by decide)

/-- Two matchings contribute the same coefficient when every tag is one. -/
def tie := instanceOf (fromComplement
  [(0,2),(0,3),(1,2),(1,3),(4,5),(4,6),(5,6)]) 7 4 (by decide)

def removeSecondTag (X : Input) : Bool :=
  X.run ((List.replicate X.draws (1 : X.fieldData.carrier)).set 1 0)

#eval check "six-vertex replay regression" (!ones replayCase)
#eval check "cancellation with equal tags" (!ones tie)
#eval check "independent tag restores the witness" (removeSecondTag tie)

/-- A tiny word program computes (x+y)*x on every pair in the
four-element field. The register offsets change after the first push. -/
@[noinline] def wordTest (S : Binary.Supply) : Bool :=
  let T := RAM.Word.tables S
  let p : List (RAM.Instr Nat) :=
    [⟨.reg 1, .reg 0, false⟩, ⟨.reg 0, .reg 2, true⟩]
  S.values.all fun x => S.values.all fun y =>
    let r := RAM.Word.metered T #[RAM.Word.enc S x, RAM.Word.enc S y] p
    r.1[3]? == some (RAM.Word.enc S ((x+y)*x)) && r.2 == 40

#eval check "word table arithmetic and metering" (wordTest (Binary.extend Binary.start))

open Uniform

#eval check "RAM input and save" Machine.inputSteps
#eval check "RAM build, map, fold and caps" Machine.loopSteps
#eval check "RAM dense mask order" Machine.denseSteps
#eval check "word RAM overflow and clipped lookup" Bounded.Tests.overflow
#eval check "word RAM power and division registers" Bounded.Tests.registers
#eval check "word RAM nested reservation and reduction" Bounded.Tests.nested
#eval check "word RAM scalar mask decoding" Bounded.Tests.masks

def checkTrial (label : String) (G : Graph) (n k : Nat) (expected : Bool)
    (drop : Option Nat := none) : IO Unit := do
  let K := (compact n).1
  let xs := Array.replicate (n*n) K.one
  let ys := match drop with
    | some i => xs.setIfInBounds i K.zero
    | none => xs
  let r := solveCompact n k (matrix n G) ys
  if r.val != expected || r.cost > 16 * budget n k then throw (IO.userError label)
  IO.println s!"Passed {label}, answer {r.val}, charged {r.cost}"

#eval checkTrial "uniform empty graph" empty 0 0 true
#eval checkTrial "uniform zero palette" complete 1 1 false
#eval checkTrial "uniform peeling" empty 5 2 true
#eval checkTrial "uniform no coloring" complete 4 2 false
#eval checkTrial "uniform two savings" cycleFour 4 2 true
#eval checkTrial "uniform replay" replayCase.graph 6 4 false
#eval checkTrial "uniform equal tags" tie.graph 7 4 false
#eval checkTrial "uniform one tag removed" tie.graph 7 4 true (some 1)

/-- At order one, the setup visits field orders 4, 16 and 256.
Startup takes 22 steps, each level takes 5 + 22 plus the writes
and computations for its entries, and the final test takes 3. -/
def setupTest : Bool :=
  let a := SetupMachine.program.run 1
  let b := (generate 1).1
  a.1.tab.q == 256 && a.1.tab.add == b.tab.add && a.1.tab.mul == b.tab.mul &&
    a.2 == 22 + 3*(5+22) + 54*(4^2+16^2+256^2) + 3

#eval check "fixed setup program, tables and meter" setupTest
#eval check "direct uniform empty graph" (solve 0 0 #[] #[]).val
#eval check "direct uniform zero palette" (!(solve 1 1 #[false] #[0]).val)

def recursiveCycle : Bool :=
  let K := (lazyField 4).1
  (solveRecursive 4 2 (matrix 4 cycleFour) (Array.replicate 16 K.one)).val

#eval check "recursive arithmetic on a four-cycle" recursiveCycle

/-- Arithmetic only. No graph search is performed at this dimension. -/
def largeField : Bool :=
  let L := lazyLevel 1024
  let x := 123456789
  let m := L.call true x L.one
  let a := L.call false x x
  L.q == 2^32 && m.1 == x && a.1 == L.zero && m.2 ≤ L.price && a.2 ≤ L.price

#eval check "recursive field at n = 1024" largeField

end DualColoring.Examples

namespace DualColoring.Examples

/-- Run the complete metered coloring program on individual bits. -/
def checkDirect (name : String) (X : Input) (expected : Bool)
    (tape : List Bool := []) : IO Unit := do
  let a := Direct.execute X tape
  let answer := match a.val with
    | none => !expected
    | some out => expected && out.length == X.n &&
      X.vertices.all (fun i => (out.map Prod.fst).contains i) &&
      Direct.check X.graph X.vertices X.r (Direct.Fast.lookup out)
  check name (answer && Direct.fairBits X == tape.length && a.cost ≤ Direct.budget X.n X.k)

#eval checkDirect "direct empty input" (instanceOf empty 0 0 (by decide)) true
#eval checkDirect "direct empty palette" (instanceOf empty 3 3 (by decide)) false
#eval checkDirect "direct peel and restore" (instanceOf empty 5 2 (by decide)) true
#eval checkDirect "direct too few edges" (instanceOf complete 4 2 (by decide)) false
#eval checkDirect "direct greedy pairs" (instanceOf cycleFour 4 2 (by decide)) true

/-- Vertex 6 peels. Vertex 5 has no complement edge afterwards. The other
five vertices form a triangle and a disjoint edge in the complement. -/
def mixed := instanceOf (fromComplement
  ([(0,1),(0,2),(1,2),(3,4)] ++ (List.range 6).map (·,6))) 7 4 (by decide)

def oddCycle := instanceOf (fromComplement
  [(0,1),(1,2),(2,3),(3,4),(4,0)]) 5 3 (by decide)

#eval check "binary pushforward"
  ((Direct.coins 6).map (Direct.blocks 2 3) == Direct.tapes 2 3)
#eval check "active branch uses three 11-bit samples"
  (Direct.shape mixed == (3,11) && Direct.blocks 11 3 (true :: List.replicate 32 false) == [1,0,0])
#eval checkDirect "direct single nonzero bit and full reconstruction" mixed true
  (true :: List.replicate 32 false)
#eval checkDirect "direct zero evaluation on a yes-instance" mixed false
  (List.replicate 33 false)
#eval checkDirect "direct odd cycle obstruction" oddCycle false
  (true :: List.replicate 32 false)

end DualColoring.Examples
