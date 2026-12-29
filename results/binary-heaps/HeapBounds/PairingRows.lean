import HeapBounds.PairingLinear

/-! Each gate or reservation bill is represented on the finite
alphabet of accepted pairs. -/
namespace HeapBounds.Inventory.Pairing
open Lower.Sorting Truncation Truncation.Concrete Swap
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false

variable {n v c p : ℕ} {a : Level n v c p}
open Upper Upper.Wake Exposure Lower Finset
namespace Value
variable {l : Upper.Layout a} (D : Turn l) (o : OrderLaw a)
  [Fintype a.S] [LinearOrder a.S] (P : Plan a.S) (q : a.S → Bool)
  (b : a.Pair → Bool)

omit [Fintype a.S] [LinearOrder a.S] in
theorem extra (x y : a.S) : Linear (fun f => D.extra b f x y) := by
  unfold Turn.extra
  apply Linear.average
  intro i
  cases i <;> cases y <;> simp only [bonus]
  · split
    · exact Linear.read _
    · exact Linear.zero
  all_goals exact Linear.zero

omit [Fintype a.S] [LinearOrder a.S] in
theorem reward (x y : a.S) : Linear (fun f => D.reward b f x y) :=
  ((extra D b x y).scale _).plus ((extra D b y x).scale _)

omit [Fintype a.S] [LinearOrder a.S] in
theorem split (x : a.Next) :
    Linear (fun f => Transition.split a q false (D.reward b f) x) := by
  rcases x with t | (⟨x,y⟩|⟨x,y⟩)
  · exact Linear.zero
  · simp only [Transition.split]
    split
    · exact reward D b x y
    · exact Linear.zero
  · exact Linear.zero

theorem gate_linear (k : ℕ) (s : Sample k) : Linear (fun f => gate D P f k s) := by
  unfold gate charge
  apply Linear.scale
  apply Linear.sum
  intro i
  apply Linear.sum
  intro j
  simp_rw [mul_comm (D.extra _ _ i j)]
  exact (extra D _ i j).scale _

theorem flag_linear (k : ℕ) (s : Sample k) : Linear (fun f => flag D o P q b f k s) := by
  unfold flag Stage.join charge Transition.vacancy
  apply Linear.scale
  apply Linear.scale
  apply Linear.sum
  intro i
  apply Linear.sum
  intro j
  simp_rw [mul_comm _ (norm _ k s)]
  apply Linear.scale
  exact Linear.average _ (fun x => split D q b x)

end Value
end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.Value.flag_linear
