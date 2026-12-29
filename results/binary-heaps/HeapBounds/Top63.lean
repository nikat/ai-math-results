import HeapBounds.Ordinary63
import HeapBounds.Layers
import HeapBounds.Partners

/-! The right candidate contributes its own high and low prices in
the second guard branch. We keep the prices weighted by the mass of
each right class, avoiding division at a possibly empty finite pool. -/
namespace HeapBounds.Inventory.Lower.ThirtyOne
open Fifteen Fifteen.Allocation
noncomputable section


def aRight (_ : ℕ) : ℝ := (14/29)*(1/30)*(2/31)
def bRight (c : ℕ) : ℝ :=
  inspect 0 (fun skip j => (15/(29*30))*(2/31)*nextKnown (opened skip j)) c

def aMass := combine aRight 0 0
def bMass := combine bRight 0 0

theorem right_pieces : aMass = 32/40455 ∧ bMass = 26/40455 ∧
    rightMass - aMass - bMass = 16/3255 := by
  have a : aMass = 32/40455 := by norm_num [aMass,combine,ready_law,aRight]
  have b : bMass = 26/40455 := by
    norm_num [bMass,combine,ready_law,bRight,inspect,nextKnown,known,doDelay,opened]
  exact ⟨a,b,by rw [right_exact,a,b]; norm_num⟩

/-- DDDd and ADDd cost five on a high visit. BDDd costs six.
The low price follows from the ordinary marginal. -/
def rightHigh (r b : ℝ) := 5*r + b

def rightOrd (r a b : ℝ) :=
  (r-a-b)*regular 0 1 + a*guardValue false 1 + b*guardValue true 1

def rightLow (r a b : ℝ) :=
  (63*rightOrd r a b - rightHigh r b)/62

theorem recover_right (r a b : ℝ) :
    price (rightHigh r b) (rightLow r a b) = rightOrd r a b := by
  unfold price rightLow
  ring

/-- The open group in A has an unexposed fifteen of code 12,
namely U(Uuu,Uuu). The corresponding seven always needs exposure. -/
def leftOrd := value15 2 2 true
def leftHigh := 1 + high 1 0 true + 1
def leftLow := 1 + (high 1 0 true + 1)/15 + (14/15)*low 1 0 true
def fillA := (61/63)*leftLow + (2/63)*(leftHigh + 3/2) - 1/63

/-- The open group in B comes from the right. The low return below
its maximum costs (31L-H)/30. Its high return costs H-1. -/
def fillB (r a b : ℝ) : ℝ :=
  let h := rightHigh r b
  let l := rightLow r a b
  let openHi := h - r
  let openLo := (31*l-h)/30
  (61/63)*((30/31)*openLo + (1/31)*(openHi+r)) +
    (2/63)*(openHi+(5/2)*r) - r/63

theorem fillB_eq (r a b : ℝ) :
    fillB r a b = (61*rightLow r a b + 2*rightHigh r b + 2*r)/63 := by
  unfold fillB
  ring

def correction (r a b : ℝ) : ℝ :=
  r*(1+(30/61)*fillA-leftOrd)+(31/61)*fillB r a b

/-- Subtract the ordinary price on the same selected pairs. The contribution
of a right win cancels. Each pair is made of two 31-key blocks. -/
theorem correction_eq (r a b : ℝ) :
    correction r a b =
    (3*r + rightOrd r a b + (30/61)*r*fillA + (31/61)*fillB r a b) -
      (2*r + r*leftOrd + rightOrd r a b) := by
  unfold correction
  ring

def formation := 2*build + 1 + ordinary + correction rightMass aMass bMass

theorem exact63 : formation = Truncation.b63 := by
  rw [formation,build_exact,ordinary_exact,right_exact,right_pieces.1,right_pieces.2.1,
    correction,fillB_eq]
  norm_num [rightHigh,rightLow,rightOrd,price,regular,guardValue,guarded,phi,
    fillA,leftOrd,leftHigh,leftLow,value15,avgDir,value7,expose,known,high,low,
    Truncation.b63]

end
end HeapBounds.Inventory.Lower.ThirtyOne
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.exact63

