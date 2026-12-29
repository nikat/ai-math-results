import HeapBounds.SerialChild
import HeapBounds.EraseLaw

/-!
# Moving an observation through repeated low calls

For any observation, the first low transition erases the effect of a
preceding high transition on the output distribution. Each additional
low transition either keeps the previous observation or advances one
child and averages the two orientations. This is an identity for laws,
so no fee is charged in these transformations.
-/
namespace HeapBounds.Truncation.Concrete.Count.Roll
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {n v c p : ℕ} {a : Level n v c p}

def settle (a : Level n v c p) (delay : Bool) : a.S ⊕ a.Pending → Dist a.S
  | .inl x => Dist.point x
  | .inr g => (a.clear delay g).out

def move (a : Level n v c p) (delay : Bool) (x : a.S) : Dist a.S :=
  (a.low true x).out.bind (settle a delay)

def walk {S : Type} (k : S → Dist S) (f : S → ℝ) : ℕ → S → ℝ
  | 0 => f
  | i+1 => fun x => (k x).eval (walk k f i)

theorem output_neutral (h : Erase.Law a) (d : Bool)
    (x : a.S) (f : a.S → ℝ) :
    (a.high true x).out.eval (fun y => (move a d y).eval f) = (move a d x).eval f := by
  let g (z : a.S ⊕ a.Pending) := (settle a d z).eval f
  have e := h.fullFee true g x
  have e0 := h.fullFee true (fun _ => 0) x
  simp only [Step.price,Dist.sub,Dist.add,Dist.const] at e e0
  change (a.high true x).out.eval (fun y => (a.low true y).out.eval g) = (a.low true x).out.eval g
  linarith only [e,e0]

def low (a : Level n v c p) := move a (Level.delayAtQ n)

variable (hp : p ≤ v+1) (f : a.Next → ℝ)

def sweep {a : Level n v c p} (hp : p ≤ v+1) (f : a.Next → ℝ) :=
  walk (move (a.next hp) true) f

def direct {a : Level n v c p} (hp : p ≤ v+1) (f : a.Next → ℝ) (i : ℕ) (x y : a.S) :=
  sweep hp f (i+1) (a.dir x y)

def sym {S : Type} (w : S → S → ℝ) (x y : S) := Prob.half.combine (w x y) (w y x)

theorem base_direct (x y : a.S) : direct hp f 0 x y =
    (Prob.reciprocal (2*n+1)).combine
      ((a.high true x).out.eval fun z => f (a.dir z y))
      ((a.low true x).out.eval fun z => f (a.returned y z)) := rfl

theorem unexposed (i : ℕ) (x y : a.S) :
    sweep hp f (i+1) (a.unknown x y) = sym (direct hp f i) x y := rfl

theorem deferred (i : ℕ) (g : a.Pending) (y : a.S) :
    sweep hp f (i+1) (.inr (.q g y)) =
      (a.clear (Level.delayAtQ n) g).out.eval (fun x => sym (direct hp f i) x y) := by
  let k := (a.clear (Level.delayAtQ n) g).out
  let w := direct hp f i
  change Prob.half.combine (k.eval (fun x => w x y)) (k.eval (fun x => w y x)) =
    k.eval (fun x => Prob.half.combine (w x y) (w y x))
  simp only [Prob.combine,Dist.add,Dist.mul]

theorem continuation (i : ℕ) (y : a.S) (z : a.S ⊕ a.Pending) :
    sweep hp f (i+1) (a.returned y z) =
      (settle a (Level.delayAtQ n) z).eval (fun x => sym (direct hp f i) x y) := by
  cases z with
  | inl x => exact unexposed hp f i x y
  | inr g => exact deferred hp f i g y

theorem direct_step (h : Erase.Law a) (i : ℕ) (x y : a.S) :
    direct hp f (i+1) x y =
      (Prob.reciprocal (2*n+1)).combine (direct hp f i x y)
        ((low a x).eval (fun z => sym (direct hp f i) z y)) := by
  let w := sweep hp f (i+1)
  have hh : (a.high true x).out.eval (fun z => w (a.dir z y)) = direct hp f i x y :=
    output_neutral (Erase.liftLaw h hp) true (a.dir x y) (sweep hp f i)
  have hl : (a.low true x).out.eval (fun z => w (a.returned y z)) =
      (low a x).eval (fun z => sym (direct hp f i) z y) :=
    congrArg (a.low true x).out.eval (funext (continuation hp f i y))
  exact congrArg₂ (Prob.reciprocal (2*n+1)).combine hh hl

end
end HeapBounds.Truncation.Concrete.Count.Roll
