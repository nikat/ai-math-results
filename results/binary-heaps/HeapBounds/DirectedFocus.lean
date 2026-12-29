import HeapBounds.SourceProd
import HeapBounds.EdgePrices

/-! Conditional product moments for the already directed source.
The prefix test is applied after the high visit to the first child. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Directed
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

def amount (z : Tag) (x : S31) : Value (focus .directed (Serial.value z) x) :=
  Value.mean (level31.high true x)
    (f := fun y => Dist.indicator Marginal.prefix31 y * Serial.value z y)
    (fun y => if h : Marginal.prefix31 y then
      (Roll.First.amountV z y).adjust (by simp [Dist.indicator,h])
      else Value.zero.adjust (by simp [Dist.indicator,h]))

def output : Hist.Group → Tag → ℤ
  | .right,.unit => 6426349055176326042184508674754150400000000000000000000000
  | .right,.h0 => 481761967503051908962432000317402808320000000000000000000
  | .right,.h1 => 32613507243384682119884975374088154808320000000000000000000
  | .right,.h2 => 64745252519266312330807518747858906808320000000000000000000
  | .right,.t0 => 12297952165730490115559754402284711608320000000000000000000
  | .rest,.unit => 1059142653656248235827534335957918412800000000000000000000000
  | .rest,.h0 => 668284392501557874350621896948961280491520000000000000000000
  | .rest,.h1 => 5963997660782799053488293576738553344491520000000000000000000
  | .rest,.h2 => 11259710929064040232625965256528145408491520000000000000000000
  | .rest,.t0 => 3175869115259383113323267044974350438891520000000000000000000
  | _,_ => 0

def check (g : Hist.Group) (z : Tag) :=
  Roll.First.agrees (Roll.First.sum (fun x => (amount z x).part) (Hist.rows g)) (output g z)

theorem output_ok (g : Hist.Group) (z : Tag) (h : check g z = true) :
    (output g z : ℝ) = Hist.size g * Hist.value g (focus .directed (Serial.value z)) := by
  rw [Hist.formula]
  simpa only [Roll.First.scale0,Int.cast_one,one_mul] using
    Roll.First.agree_ok (amount z) (Hist.rows g) h

theorem input_ok (g : Hist.Group) (z : Tag) :
    (Roll.First.value0 g z : ℝ) = Hist.size g * Hist.value g (Serial.value z) := by
  rw [Hist.formula]
  exact Roll.start_ok g z

def table : Joint := fun _ _ z t =>
  2 * output .right z * Roll.First.value0 .left t * Hist.size .rest * Hist.size .rest +
  311 * output .rest z * Roll.First.value0 .rest t * Hist.size .right * Hist.size .left

def mass : ℝ := Hist.size .right * (Hist.size .left : ℝ) * Hist.size .rest *
  Hist.size .rest * weight .directed

theorem table_ok (z t : Tag) (h : check .right z = true) (e : check .rest z = true) :
    (table 0 0 z t : ℝ) = mass * (projected .directed).eval
        (fun p => Serial.value z p.1 * Serial.value t p.2) := by
  unfold table
  push_cast
  rw [output_ok .right z h,output_ok .rest z e,input_ok,input_ok]
  have j := joint .directed (by decide) (by decide) (Serial.value z) (Serial.value t)
  unfold mass
  rw [mul_assoc _ (weight .directed), mul_comm (weight .directed),j]
  change 2 * ((Hist.size .right:ℝ) * _) * ((Hist.size .left:ℝ) * _) * _ * _ + _ =
    _ * (2 * (Hist.value .right (focus .directed (Serial.value z)) * Hist.value .left (Serial.value t)) +
      311 * (Hist.value .rest (focus .directed (Serial.value z)) * Hist.value .rest (Serial.value t)))
  ring

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Directed
