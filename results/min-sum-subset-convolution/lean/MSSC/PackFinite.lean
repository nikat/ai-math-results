import MSSC.PackBudget

/-! An integer packing bound with all parameters finite. Its hypotheses
are arithmetic inequalities about the requested dimensions and budget. -/
namespace MSSC.Pack.Schedule
variable (D : Schedule)

def lengthBound (l : Nat) := D.total * D.up l + 1
def size (n : Nat) := 8^n*D.demand *
  (D.ux*(D.uy*(D.uz*(D.lengthBound (D.rise n 1))^D.factors)))

theorem initial (l : Nat) : Budget (D.start l) (D.lengthBound l ^ D.factors) := by
  have x := Nat.mul_le_mul_left D.x (Nat.le_of_lt (D.up_gt l))
  have y := Nat.mul_le_mul_left D.y (Nat.le_of_lt (D.up_gt l))
  have z := Nat.mul_le_mul_left D.z (Nat.le_of_lt (D.up_gt l))
  have eq : D.lengthBound l = D.x*D.up l+D.y*D.up l+D.z*D.up l+1 := by
    rw [lengthBound,total,Nat.add_mul,Nat.add_mul]
  have a := ((Budget.mult (D.y*D.up l) (D.z*l)).mono (show _ ≤ D.lengthBound l by omega)).rot.rot
  have b := ((Budget.mult (D.z*l) (D.x*l)).mono (show _ ≤ D.lengthBound l by omega)).rot
  have c := (Budget.mult (D.x*l) (D.y*l)).mono (show _ ≤ D.lengthBound l by omega)
  have g := ((c.powers D.k).both (b.powers D.j)).both (a.powers D.i)
  rw [← Nat.pow_add,← Nat.pow_add,show D.k+D.j+D.i=D.factors by unfold factors; omega] at g
  exact g

theorem rectangle_budget (n : Nat) {a b c : Nat}
    (ha : a ≤ D.byDim^n) (hb : b ≤ D.bx^n) (hc : c ≤ D.bz^n) :
    Budget (rectangle a b c) (D.size n) := by
  obtain ⟨G⟩ := D.simulation n ha hb hc
  exact ((D.initial _).framed _ _ _ _).step G

end MSSC.Pack.Schedule
