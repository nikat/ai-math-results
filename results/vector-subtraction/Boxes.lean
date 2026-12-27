import Bridge

namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 1200000


def lim (L : Int) := max (6*L) (4*L+10)
def Off (L X : Int) := 0 ≤ X ∧ X < 2*L-1
def Box (L i : Int) := -10 ≤ i ∧ i < lim L
def condA (L X Y i j : Int) :=
  j+2 ≤ i ∨ (i = j+1 ∧ X+5 ≤ Y+2*L) ∨ (i = j ∧ X+2 ≤ Y)
def condB (L i j : Int) := 2 ≤ i ∧ 2 ≤ j ∧ i < j+2*L ∧ j < i+2*L

def Window (L : Int) : Prop :=
  ∀ X Y i j, Off L X → Off L Y → Box L i → Box L j →
  (i+2*L < lim L → j+2 < lim L → condA L X Y i j → atIndex L X Y i j ≠ 4 →
    atIndex L X Y i j = atIndex L X Y (i+2*L) (j+2)) ∧
  (i+(2*L+2) < lim L → j+(2*L+2) < lim L → condB L i j →
    atIndex L X Y i j = atIndex L X Y (i+(2*L+2)) (j+(2*L+2)))


variable {L X Y i j : Int}

theorem strict_edge (hL : L ≥ 3) (hX : Off L X) (hi : Box L i) (hj : Box L j)
    (e : 0 ≤ X+2*i+(2*L-1)*j) : -10 < j := by
  unfold Box lim at hi hj
  unfold Off at hX
  apply Classical.byContradiction
  intro h
  rw [show j = -10 by omega] at e
  omega


end Grundy
