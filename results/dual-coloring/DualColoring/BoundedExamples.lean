import DualColoring.BoundedImage

/-!
# Small executable tests on scalar memory

The register width is intentionally tiny. Each run exercises
the scalar memory plan, expanded gates, first-order controller and word bank. The time limits
here are specific to these hand-written test programs.
-/
namespace DualColoring.Uniform.Bounded.Tests
open VM.Scalar

private def check (c : Code true) (w n k fuel want : Nat)
    (a : Array Bool := #[]) (xs : Vec := #[]) : Bool :=
  let nw := Word.ofNat w n
  let kw := Word.ofNat w k
  let s := initial c w n k a xs
  let good : VM.Scalar.State w → Bool
    | .ret _ (.num x) [] => x.val == want
    | _ => false
  let fixed := Controller.execute nw kw (fuel*6) ⟨s,.ready⟩
  let words := (Controller.Image.drive nw kw (Controller.Image.pack c ⟨s,.ready⟩) (fuel*6)).unpack
  let fine := match fixed.mode with
    | .ready => good fixed.core
    | _ => false
  let bank := match words.mode with
    | .ready => good words.core
    | _ => false
  bank && fine && good (drive nw kw fuel s) &&
    match Expanded.execute nw kw (fuel*6) (.done s) with
    | .done t => good t
    | _ => false

private def left {b : Bool} : Code b := .calc .fst .arg .arg .arg
private def right {b : Bool} : Code b := .calc .snd .arg .arg .arg

/-- All three mathematical intermediate values exceed an eight-bit word.
The lookup must miss, including when a wrapped index would be zero. -/
def overflow : Bool :=
  let over : Code true := .calc .times (.lit 128) (.lit 2) (.lit 200)
  let shift : Code true := .calc .pow2 (.lit 255) .arg (.lit 203)
  let index : Code true := .calc .plus (.lit 255) (.lit 1) (.lit 4)
  check over 8 1 0 10 200 && check shift 8 1 0 10 203 &&
    check (.use right (.calc .get right index (.lit 73))) 8 2 1 50 73
      #[false,true,true,false] #[9,8,7,6]

/-- The cap and logarithm use a counter and a single accumulator. -/
def registers : Bool :=
  check (.bound 3) 8 3 1 8 125 &&
    check (.calc .log (.lit 255) .arg .arg) 8 2 1 10 7 &&
    check (.calc .log (.lit 0) .arg .arg) 8 2 1 10 0

/-- A reserved output array survives both nested scans. -/
def nested : Bool :=
  let indices : Code false := .build 2 (.lit 99) right
  let digits : Code false := .map 1 indices (.calc .plus right (.lit 1) (.lit 10))
  let combine : Code true :=
    .use right (.calc .plus left (.calc .times (.lit 10) right (.lit 900)) (.lit 900))
  check (.fold 1 digits (.lit 0) combine) 10 1 0 300 321 &&
    check (.fold 0 digits (.lit 0) combine) 10 1 0 220 1

/-- Mask 6 on three bits must have two elements in descending order.
The mask at dimension zero is present and has no elements. -/
def masks : Bool :=
  let table : Code true := .dense (.lit 5) right
  let mask (i : Nat) : Code true := .calc .get table (.lit i) (.lit 0)
  let elem (j : Nat) : Code true := .calc .get (mask 6) (.lit j) (.lit 99)
  check (elem 0) 8 3 3 200 2 && check (elem 1) 8 3 3 200 1 &&
    check (elem 2) 8 3 3 200 99 &&
    check (.calc .length table .arg .arg) 8 0 0 30 1 &&
    check (.calc .length (mask 0) .arg .arg) 8 0 0 42 0

end DualColoring.Uniform.Bounded.Tests
