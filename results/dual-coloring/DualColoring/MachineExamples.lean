import DualColoring.MachineTheorem

/-!
# Deterministic transition tests on small hand-written programs

Each test checks the first terminal step, the returned value, and the same
answer at the (usually larger) structural time bound.
-/
namespace DualColoring.Uniform.Machine

private def checkSteps (c : Code true) (n k steps : Nat) (accept : Val → Bool)
    (a : Array Bool := #[]) (xs : Vec := #[]) : Bool :=
  let observe (i : Nat) :=
    match execute n k i (start c n k a xs) with
    | .ret v [] => some v
    | _ => none
  (observe (steps-1)).isNone && (observe steps).any accept &&
    decide (steps ≤ c.rate n k) && (observe (c.rate n k)).any accept

private def left {b : Bool} : Code b := .calc .fst .arg .arg .arg
private def right {b : Bool} : Code b := .calc .snd .arg .arg .arg

/-- Read matrix entry 1, save it, and add tape entry 2 from the old input.
The projection and environment switch cost 9, the save and lookup 16,
and the final addition with the second lookup 31. -/
def inputSteps : Bool :=
  let c : Code true := .use right
    (.save (.up (.calc .get left (.lit 1) (.lit 99)))
      (.calc .plus right (.calc .get (.calc .snd left .arg .arg) (.lit 2) (.lit 99)) .arg))
  checkSteps c 2 1 56 (fun | .num 6 => true | _ => false)
    #[false, true, true, false] #[2, 3, 5, 7]

/-- With n=1 the build cap is 9 and the map cap is 3. The fold computes
1 + 10 * (2 + 10 * 3). A cap of one leaves only the first digit.
Build takes 88 steps, map adds 50, and the fold adds 7 + 3 * 36
with exponent one, or 6 + 36 with exponent zero. -/
def loopSteps : Bool :=
  let indices : Code false := .build 2 (.lit 99) right
  let digits : Code false := .map 1 indices (.calc .plus right (.lit 1) .arg)
  let combine : Code true := .use right (.calc .plus left (.calc .times (.lit 10) right .arg) .arg)
  checkSteps (.fold 1 digits (.lit 0) combine) 1 0 253 (fun | .num 321 => true | _ => false) &&
    checkSteps (.fold 0 digits (.lit 0) combine) 1 0 180 (fun | .num 1 => true | _ => false)

/-- A request for five bits is capped by k. At k=3 there are eight
masks and twelve set bits, so the cost is 4 + 8 * 14 + 12.
At k=0 the array still contains one mask. -/
def denseSteps : Bool :=
  let c : Code true := .dense (.lit 5) right
  checkSteps c 3 3 128 (fun
    | .vec [.vec [], .vec [.num 0], .vec [.num 1], .vec [.num 1, .num 0],
        .vec [.num 2], .vec [.num 2, .num 0], .vec [.num 2, .num 1],
        .vec [.num 2, .num 1, .num 0]] => true
    | _ => false) &&
    checkSteps c 0 0 15 (fun | .vec [.vec []] => true | _ => false)

end DualColoring.Uniform.Machine
