import Base
import Bridge

/-! The insertion lemma for T(2, 4m+1). No base hypothesis in the conclusion.
L = 2m+1 is odd. sep c 7 z means z is not strictly inside (c,c+7).
The artificial value 4 is used exactly for points outside the quadrant. -/
namespace Grundy
set_option autoImplicit false

theorem insertion {L X Y i j c : Int}
    (hL : 49 ≤ L) (ho : L % 2 = 1)
    (hX : 0 ≤ X ∧ X < 2*L-1) (hY : 0 ≤ Y ∧ Y < 2*L-1)
    (hi : -10 ≤ i ∧ i < 6*L) (hj : -10 ≤ j ∧ j < 6*L)
    (hc : 0 ≤ c) (he : c+7 ≤ L)
    (a : sep c 7 (L-X/2)) (b : sep c 7 (L-Y/2))
    (u : sep c 7 (rho L i)) (v : sep c 7 (rho L j)) :
    atIndex L X Y i j =
    atIndex (L+2) (offPlus L c X) (offPlus L c Y) (idxPlus L c i) (idxPlus L c j) :=
  insertion_if Cert.checked hL ho hX hY hi hj hc he a b u v

/-- The insertion fails at length 6, even for a legal point in both games.
The cut is c = 1, the four marks are 1,1,7,7. -/
theorem gap_six :
    sep 1 6 (49-96/2) ∧ sep 1 6 (rho 49 7) ∧ sep 1 6 (rho 49 252) ∧
    offPlus 49 1 96 = 100 ∧ idxPlus 49 1 7 = 9 ∧ idxPlus 49 1 252 = 264 ∧
    atIndex 49 96 96 7 252 = 3 ∧ atIndex 51 100 100 9 264 = 2 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold sep; decide
  · unfold sep; decide
  · unfold sep; decide
  · decide
  · decide
  · decide
  · exact Pack.read_value (by decide) (by decide) Cert.from49
      (a:=96) (b:=96) (c:=17) (d:=262) (by decide +kernel)
      (by unfold Off; decide) (by unfold Off; decide) (by unfold Box; decide) (by unfold Box; decide) rfl rfl rfl rfl
  · exact Pack.read_value (by decide) (by decide) Cert.from51
      (a:=100) (b:=100) (c:=19) (d:=274) (by decide +kernel)
      (by unfold Off; decide) (by unfold Off; decide) (by unfold Box; decide) (by unfold Box; decide) rfl rfl rfl rfl

#print axioms insertion
#print axioms gap_six
end Grundy
