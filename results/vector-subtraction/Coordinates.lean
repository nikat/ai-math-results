import Boxes
import Reduction
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {b L X Y i j x y : Int}

theorem sat (hb : 5 ≤ b) (x y z : Int) (hy : b*x ≤ 2*y) (hz : b*x ≤ 2*z) :
    sg b x y = sg b x z := by
  generalize eq : (x+1).toNat = n
  induction n using Nat.strongRecOn generalizing x y z with
  | ind n ih =>
    rw [sg.eq_1 b x y,sg.eq_1 b x z]
    by_cases h : x < 0
    · rw [if_pos (by omega),if_pos (by omega)]
    have pos := Int.mul_nonneg (show 0 ≤ b by omega) (show 0 ≤ x by omega)
    have sq := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ b by omega)
    rw [if_neg (by omega),if_neg (by omega)]
    have smaller : ∀ a c d : Int, a < x → b*a ≤ 2*c → b*a ≤ 2*d → sg b a c = sg b a d :=
      fun a c d lt m k => ih (a+1).toNat (by omega) a c d m k rfl
    congr 1
    · apply smaller <;> (try simp only [Int.mul_sub]) <;> omega
    · apply smaller <;> (try simp only [Int.mul_sub]) <;> omega
    · apply smaller <;> (try simp only [Int.mul_sub,Int.mul_add]) <;> omega

def loc (b X i j : Int) := X + 2*i + b*j

theorem cover (hb : 5 ≤ b) (x y : Int) :
    ∃ X Y i j : Int, (0 ≤ X ∧ X < b) ∧ (0 ≤ Y ∧ Y < b) ∧
      x = loc b X i j ∧ y = loc b Y j i := by
  let k := (y-x)/(b-2)
  let t := (y-x)%(b-2)
  let j := (x-2*k)/(b+2)
  let z := (x-2*k)%(b+2)
  have ht : 0 ≤ t := Int.emod_nonneg _ (by omega)
  have ht' : t < b-2 := Int.emod_lt_of_pos _ (by omega)
  have hz : 0 ≤ z := Int.emod_nonneg _ (by omega)
  have hz' : z < b+2 := Int.emod_lt_of_pos _ (by omega)
  have e : (b-2)*k + t = y-x := Int.ediv_add_emod _ _
  have f : (b+2)*j + z = x-2*k := Int.ediv_add_emod _ _
  rw [Int.sub_mul] at e
  rw [Int.add_mul] at f
  by_cases hy : z+t < b
  · refine ⟨z,z+t,j+k,j,⟨by omega,by omega⟩,⟨by omega,hy⟩,?_,?_⟩ <;>
      simp only [loc,Int.mul_add] <;> omega
  · refine ⟨z-2,z+t-b,j+k+1,j,⟨by omega,by omega⟩,⟨by omega,by omega⟩,?_,?_⟩ <;>
      simp only [loc,Int.mul_add,Int.mul_one] <;> omega

theorem diff (b X Y i j : Int) :
    loc b Y j i - loc b X i j = Y-X+(b-2)*(i-j) := by
  simp only [loc,Int.sub_mul,Int.mul_sub]
  omega

theorem right_index (hb : 5 ≤ b) (hX : 0 ≤ X ∧ X < b) (hY : 0 ≤ Y ∧ Y < b)
    (h : 2 ≤ Y-X+(b-2)*(i-j)) : j ≤ i := by
  apply Classical.byContradiction
  intro lt
  have p := Int.mul_le_mul_of_nonneg_left (by omega : i-j ≤ -1) (by omega : 0 ≤ b-2)
  rw [Int.mul_neg,Int.mul_one] at p
  omega

theorem guard_right (hL : 3 ≤ L) (hX : Off L X) (hY : Off L Y)
    (h : 2 ≤ Y-X+(2*L-1-2)*(i-j)) : condA L X Y i j := by
  have a := right_index (by omega : 5 ≤ 2*L-1) hX hY h
  unfold condA
  by_cases k : i-j=0
  · rw [k, Int.mul_zero] at h; omega
  by_cases l : i-j=1
  · rw [l, Int.mul_one] at h; omega
  omega

-- Bound the indices from below by ruling out the two artificial edges.
theorem above_bottom (hL : 3 ≤ L) (hX : Off L X)
    (hi : i < lim L) (h : 0 ≤ loc (2*L-1) X i j) : -10 ≤ j := by
  apply Classical.byContradiction
  intro neg
  have e := Int.mul_le_mul_of_nonneg_left (by omega : j ≤ -10) (by omega : 0 ≤ 2*L-1)
  unfold lim at hi
  unfold Off at hX
  unfold loc at h
  omega

theorem height_bound (hb : 5 ≤ b) (e : b=2*L-1)
    (hx : 0 ≤ loc b X i j) (hy : loc b Y j i ≤ b*(3*L))
    (hX : X < b) (hY : 0 ≤ Y) : i ≤ 3*L+3 := by
  apply Classical.byContradiction
  intro big
  have b0 : 0 ≤ b := by omega
  have b2 := Int.mul_le_mul_of_nonneg_left hb b0
  have lower := Int.mul_le_mul_of_nonneg_left (by omega : 3*L+3 ≤ i) (by omega : 0 ≤ b*b-4)
  have upper := Int.mul_le_mul_of_nonneg_left hy b0
  have zp := Int.mul_nonneg b0 hY
  unfold loc at upper hx
  rw [Int.mul_add,Int.mul_add,Int.mul_left_comm b 2,← Int.mul_assoc b b i,
      ← Int.mul_assoc b b (3*L)] at upper
  rw [Int.sub_mul,Int.sub_mul,Int.mul_add (b*b)] at lower
  omega

theorem full_value (hb : 5 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) : sg b x y ≠ 4 := by
  rw [sg.eq_1,if_neg (by omega)]
  exact Nat.ne_of_lt (mex_spec _ _ _).1

theorem sg_here (L X Y i j : Int) :
    sg (2*L-1) (loc (2*L-1) X i j) (loc (2*L-1) Y j i) = atIndex L X Y i j := by
  unfold atIndex loc
  congr 1 <;> omega

end Grundy
