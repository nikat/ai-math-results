import HeapBounds.PairingPool

/-! The 255-key event is required to price the final reservation. -/
namespace HeapBounds.Truncation.Concrete.Boundary
noncomputable section
def take7 (z : layer7.S) := !layer6.isD z

theorem unordered7 (x y : layer6.S) (f : layer7.S → ℝ) :
    (run7.run false (layer6.unknown x y)).out.eval (fun z => if take7 z then 0 else f z) =
      (run7.run true (layer6.unknown x y)).out.eval f / 255 := by
  let top := fun x y => (layer6.high true x).out.eval fun z => f (layer6.dir z y)
  let other := fun x y => (layer6.low true x).out.eval fun z =>
    if take7 (layer6.returned y z) then 0 else f (layer6.returned y z)
  have zero (r s : layer6.S) : other r s = 0 := by
    have eq : (fun z => if take7 (layer6.returned s z) then 0 else f (layer6.returned s z)) =
        fun _ => (0:ℝ) := by funext z; cases z <;> rfl
    unfold other
    rw [eq,Dist.const]
  change Prob.half.combine ((Prob.reciprocal 255).combine (top x y) (other x y))
    ((Prob.reciprocal 255).combine (top y x) (other y x)) =
    Prob.half.combine (top x y) (top y x)/255
  rw [zero,zero]
  simp only [Prob.combine,Prob.reciprocal]
  push_cast
  ring


theorem pool7_high : run7.Highest pool7 255 take7 := by
  unfold pool7 Level.continuing
  dsimp only
  apply run7.under_map
  intro z
  exact unordered7 z.1 z.2


end
end HeapBounds.Truncation.Concrete.Boundary

#print axioms HeapBounds.Truncation.Concrete.Boundary.pool7_high
