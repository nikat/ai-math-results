import Boxes
namespace Grundy
def Witness (L : Int) : Prop :=
  atIndex L (2*L-4) 0 (L+1) L = 1 ∧
  atIndex L (2*L-4) 0 (3*L+1) (L+2) = 3 ∧
  atIndex L (2*L-2) 2 (2*L) 1 = 2 ∧
  atIndex L (2*L-2) 2 (4*L+2) (2*L+3) = 3


def SmallWindows := ∀ L : Int, 3 ≤ L → L ≤ 41 → L%2=1 → Window L
def SmallSharp := ∀ L : Int, 3 ≤ L → L ≤ 41 → L%2=1 → Witness L
end Grundy
