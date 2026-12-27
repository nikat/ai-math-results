import Insertion

/-! Link the local rule to the original game, without any external oracle. -/
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- SG for moves (2,b), (b,2), (b+2,b+2), with 4 as the outside marker.
    The first component strictly decreases on all three recursive calls. -/
def sg (b x y : Int) : Nat :=
  if b ≤ 0 ∨ x < 0 ∨ y < 0 then 4
  else mex (sg b (x-2) (y-b)) (sg b (x-b) (y-2)) (sg b (x-(b+2)) (y-(b+2)))
termination_by (x+1).toNat
decreasing_by all_goals omega

theorem mex_spec (a b c : Nat) :
    let v := mex a b c
    v < 4 ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧
    (∀ t : Nat, t < v → t = a ∨ t = b ∨ t = c) := by
  simp only [mex, Bool.and_eq_true, bne_iff_ne]
  (repeat' split) <;> refine ⟨by omega,by omega,by omega,by omega,?_⟩ <;>
    intro t ht <;> omega

def game : Score := fun L x y => sg (2*L-1) (coord L x y) (coord L y x)

theorem dec_first (L : Int) (x y : Axis) :
    coord L (x.prev L) y = coord L x y - 2 := by
  unfold coord
  rw [(Axis.prev_coord L x).1, (Axis.prev_coord L x).2]
  omega

theorem dec_second (L : Int) (x y : Axis) :
    coord L x (y.prev L) = coord L x y - (2*L-1) := by
  unfold coord
  rw [(Axis.prev_coord L y).2,Int.mul_sub,Int.mul_one]
  omega

theorem dec_both (L : Int) (x y : Axis) :
    coord L (x.prev L) (y.prev L) = coord L x y - (2*L-1+2) := by
  rw [dec_first,dec_second]
  omega

theorem game_law : Law game := by
  intro L hL x y _ _
  unfold game legal
  rw [sg.eq_1]
  constructor
  · intro h
    rw [if_neg (by omega),dec_first,dec_second,dec_second,dec_first,dec_both,dec_both]
  · intro h
    rw [if_pos (by omega)]

theorem can_prev {L : Int} {x : Axis} (hx : x.ok L) (hL : L ≥ 49)
    (h : -10 < x.idx L) : (x.prev L).ok L := by
  have ht : -10 < x.t := by
    by_cases a : x.t < 0
    · simp [Axis.idx, hx.2.2.2.2.2.2.2.2.2 a] at h
      exact h
    · omega
  unfold Axis.prev
  split <;> simp only [Axis.ok] at * <;> omega

theorem unique {F H : Score} (lf : Law F) (lh : Law H) (L : Int) (hL : 49 ≤ L)
    (x y : Axis) (hx : x.ok L) (hy : y.ok L) : F L x y = H L x y := by
  generalize e : rank L x y = n
  induction n using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    have f := lf L hL x y hx hy
    have h := lh L hL x y hx hy
    by_cases le : legal L x y
    · have hi := above_low hL hx hy le.2
      have hj := above_low hL hy hx le.1
      have px := can_prev hx hL hi
      have py := can_prev hy hL hj
      have ex := (Axis.prev_coord L x).2
      have ey := (Axis.prev_coord L y).2
      have smaller : ∀ u v : Axis, u.ok L → v.ok L → rank L u v < n → F L u v = H L u v :=
        fun u v hu hv lt => ih _ lt u v hu hv rfl
      unfold rank at e
      rw [f.1 le,h.1 le,smaller _ _ px hy (by unfold rank; omega),
        smaller _ _ hx py (by unfold rank; omega),smaller _ _ px py (by unfold rank; omega)]
    · rw [f.2 le,h.2 le]

end Grundy
