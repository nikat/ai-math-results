import Transfer
import Coordinates

/-! Two boundary tests suffice. The induction orders the two comparisons
by the sum of the translated indices, taking the diagonal one first on ties. -/
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {L b X Y i j p r x y n : Int}

def Slant (L X Y i j : Int) :=
  atIndex L X Y i j = atIndex L X Y (i+2*L) (j+2)

def Diag (L X Y i j : Int) :=
  atIndex L X Y i j = atIndex L X Y (i+(2*L+2)) (j+(2*L+2))

/-- The two positive tests alone suffice for the global implications.
Window records the additional negative tests used for sharpness. -/
def Tests (L : Int) : Prop :=
  ∀ X Y i j, Off L X → Off L Y → Box L i → Box L j →
    (i ≤ 4*L → edgeA i j → condA L X Y i j → atIndex L X Y i j ≠ 4 → Slant L X Y i j) ∧
    (j ≤ 4 → condB L i j → Diag L X Y i j)

theorem Window.tests (h : Window L) : Tests L := by
  intro X Y i j hx hy hi hj
  have t := h X Y i j hx hy hi hj
  exact ⟨t.1,t.2.1⟩

theorem slant_iff (e : b = 2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4) :
    Slant L X Y i j ↔ shiftEq b p r (loc b X i j) (loc b Y j i) := by
  subst b
  unfold Slant shiftEq
  rw [sg_here]
  apply iff_of_eq
  congr 2 <;> simp only [loc,atIndex,Int.mul_add] <;> congr 1 <;> omega

theorem diag_iff (e : b = 2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4) :
    Diag L X Y i j ↔ shiftEq b (p+r) (p+r) (loc b X i j) (loc b Y j i) := by
  subst b
  unfold Diag shiftEq
  rw [sg_here]
  apply iff_of_eq
  congr 2 <;> simp only [loc,atIndex,Int.mul_add] <;> congr 1 <;> omega

theorem index_mex (hl : 3 ≤ L) (hx : 0 ≤ loc (2*L-1) X i j)
    (hy : 0 ≤ loc (2*L-1) Y j i) :
    atIndex L X Y i j = mex (atIndex L X Y (i-1) j) (atIndex L X Y i (j-1))
      (atIndex L X Y (i-1) (j-1)) := by
  unfold loc at hx hy
  unfold atIndex
  rw [sg.eq_1,if_neg (by omega)]
  simp only [Int.mul_sub,Int.mul_one]
  congr 2 <;> omega

theorem index_options {a d : Int} (hl : 3 ≤ L) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hx : 0 ≤ loc (2*L-1) X i j) (hy : 0 ≤ loc (2*L-1) Y j i)
    (u : atIndex L X Y (i-1) j = atIndex L X Y (i-1+a) (j+d))
    (v : atIndex L X Y i (j-1) = atIndex L X Y (i+a) (j-1+d))
    (w : atIndex L X Y (i-1) (j-1) = atIndex L X Y (i-1+a) (j-1+d)) :
    atIndex L X Y i j = atIndex L X Y (i+a) (j+d) := by
  have ma := Int.mul_nonneg (by omega : 0 ≤ 2*L-1) ha
  have md := Int.mul_nonneg (by omega : 0 ≤ 2*L-1) hd
  have x' : 0 ≤ loc (2*L-1) X (i+a) (j+d) := by
    unfold loc at *; rw [Int.mul_add (2*L-1)]; omega
  have y' : 0 ≤ loc (2*L-1) Y (j+d) (i+a) := by
    unfold loc at *; rw [Int.mul_add (2*L-1)]; omega
  rw [index_mex hl hx hy,index_mex hl x' y',u,v,w]
  congr 2 <;> omega

theorem pos_loc (hl : 3 ≤ L) (hx : Off L X) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    0 ≤ loc (2*L-1) X i j := by
  have := Int.mul_nonneg (by omega : 0 ≤ 2*L-1) hj
  unfold loc
  have := hx.1
  omega

theorem far_right (hl : 3 ≤ L) (hx : Off L X) (hy : Off L Y) (hk : j+2 ≤ i) :
    loc (2*L-1) X i j + 2 ≤ loc (2*L-1) Y j i := by
  have d := diff (2*L-1) X Y i j
  have t := Int.mul_le_mul_of_nonneg_left (by omega : 2 ≤ i-j) (by omega : 0 ≤ 2*L-1-2)
  unfold Off at hx hy
  omega

-- On the physical wall x < b+2 a single saturation bound gives a
-- representative inside the closed square, even when the original j is negative.
theorem nearA (hl : 3 ≤ L) (e : b = 2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4)
    (w : Tests L) (hx : 0 ≤ x) (hx' : x < b+2) (hy : x+2 ≤ y)
    (cap : y ≤ b*(3*L)) : shiftEq b p r x y := by
  have hb : 5 ≤ b := by omega
  obtain ⟨X,Y,i,j,hX,hY,rfl,rfl⟩ := cover hb x y
  have top := height_bound hb e hx cap hX.2 hY.1
  have d := diff b X Y i j
  have ji := right_index hb hX hY (by omega : 2 ≤ Y-X+(b-2)*(i-j))
  have bot : j ≤ 0 := by
    apply Classical.byContradiction
    intro hp
    have t := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ j) (by omega : 0 ≤ b)
    rw [Int.mul_one] at t
    unfold loc at hx'
    omega
  apply (slant_iff e ep er).mp
  subst b
  have li := above_bottom hl hY (by unfold lim; omega : j < lim L) (by omega : 0 ≤ loc (2*L-1) Y j i)
  have lj := above_bottom hl hX (by unfold lim; omega : i < lim L) hx
  have hv := full_value hb hx (by omega : 0 ≤ loc (2*L-1) Y j i)
  rw [sg_here] at hv
  exact (w X Y i j hX hY ⟨li,by unfold lim; omega⟩ ⟨lj,by unfold lim; omega⟩).1
    (by omega) (.inl bot) (guard_right hl hX hY (by omega)) hv

theorem stripA (hl : 3 ≤ L) (e : b = 2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4)
    (w : Tests L) (hx : 0 ≤ x) (hx' : x < b+2) (hy : x+2 ≤ y) :
    shiftEq b p r x y := by
  by_cases small : y ≤ b*(3*L)
  · exact nearA hl e ep er w hx hx' hy small
  have hb : 5 ≤ b := by omega
  have sb := Int.mul_le_mul_of_nonneg_left (by omega : 3 ≤ L) (by omega : 0 ≤ b)
  have t := Int.mul_le_mul_of_nonneg_left (by omega : x+p ≤ 10*L) (by omega : 0 ≤ b)
  have t' := Int.mul_le_mul_of_nonneg_left (by omega : x ≤ 2*L) (by omega : 0 ≤ b)
  rw [Int.mul_left_comm b 10] at t
  have er0 := er
  rw [Int.mul_left_comm b 2] at t' er
  rw [Int.mul_left_comm b 3] at small
  have a := nearA hl e ep er0 w hx hx' (by rw [Int.mul_left_comm b 3]; omega : x+2 ≤ b*(3*L)) (Int.le_refl _)
  rw [Int.mul_left_comm b 3] at a
  unfold shiftEq at *
  rw [sat hb x y (3*(b*L)) (by omega) (by omega),
      sat hb (x+p) (y+r) (3*(b*L)+r) (by omega) (by omega)]
  exact a


def Front (L i j : Int) := condB L i j ∨ (5 ≤ j ∧ i = j+2*L)

def Slants (L n : Int) : Prop :=
  ∀ X Y i j, Off L X → Off L Y → i+j+(2*L+2) ≤ n → 0 ≤ loc (2*L-1) X i j →
    loc (2*L-1) X i j + 2 ≤ loc (2*L-1) Y j i → Slant L X Y i j

def Diagonals (L n : Int) : Prop :=
  ∀ X Y i j, Off L X → Off L Y → i+j+2*(2*L+2) ≤ n → Front L i j → Diag L X Y i j

theorem Diag.mirror (hl : 3 ≤ L) (h : Diag L Y X j i) : Diag L X Y i j := by
  simp only [Diag,←sg_here] at h ⊢
  rw [sg_swap _ _ _ (by omega),h,sg_swap _ _ _ (by omega)]

-- The two indices of a predecessor are at least four. If the difference
-- is 2L or 2L+1, peel off w to bring it back to two or three.
theorem diag_option (hl : 3 ≤ L) (a : Slants L n) (d : Diagonals L n)
    (hx : Off L X) (hy : Off L Y) (hn : i+j+2*(2*L+2) ≤ n)
    (hj : 4 ≤ j) (lo : j ≤ i) (hi : i ≤ j+2*L+1) : Diag L X Y i j := by
  by_cases small : i < j+2*L
  · exact d X Y i j hx hy hn (.inl (by unfold condB; omega))
  let u := i-2*L
  let v := j-2
  have pos : 2 ≤ v ∧ v+2 ≤ u ∧ u ≤ v+3 := by unfold u v; omega
  have corner (s t : Int) (ht : 0 ≤ t) (hs : t+2 ≤ s) (h : s+t+(2*L+2) ≤ n) :=
    a X Y s t hx hy h (pos_loc hl hx (by omega) ht) (far_right hl hx hy hs)
  have f := corner u v (by omega) (by omega) (by unfold u v; omega)
  have g := d X Y u v hx hy (by unfold u v; omega) (.inl (by unfold condB; omega))
  have k := corner (u+(2*L+2)) (v+(2*L+2)) (by omega) (by omega) (by unfold u v; omega)
  unfold Diag at g ⊢
  unfold Slant at f k
  rw [show u+2*L=i by unfold u; omega,show v+2=j by unfold v; omega] at f
  rw [←f,g,k]
  congr 1 <;> simp only [u,v] <;> omega

theorem next_diag (hl : 3 ≤ L) (w : Tests L) (a : Slants L n) (d : Diagonals L n) :
    Diagonals L (n+1) := by
  intro X Y i j hx hy hn front
  unfold Front condB at front
  by_cases low : j ≤ 4
  · exact (w X Y i j hx hy (by unfold Box lim; omega)
      (by unfold Box lim; omega)).2 low (by unfold condB; omega)
  apply index_options hl (by omega) (by omega) (pos_loc hl hx (by omega) (by omega))
    (pos_loc hl hy (by omega) (by omega))
  · by_cases order : j ≤ i-1
    · exact diag_option hl a d hx hy (by omega) (by omega) order (by omega)
    · exact Diag.mirror hl (diag_option hl a d hy hx (by omega) (by omega) (by omega) (by omega))
  · exact diag_option hl a d hx hy (by omega) (by omega) (by omega) (by omega)
  · exact diag_option hl a d hx hy (by omega) (by omega) (by omega) (by omega)

-- The third comparison starts at P-Q+w and ends at P+w. The equal
-- target rank is intentional. Its diagonal equality is already available.
theorem slant_corner (hl : 3 ≤ L) (a : Slants L n) (d : Diagonals L (n+1))
    (hx : Off L X) (hy : Off L Y) (hn : i+j+(2*L+2) ≤ n+1)
    (hd : loc (2*L-1) X i j + 2 ≤ loc (2*L-1) Y j i)
    (hi : 4*L < i) (lo : j ≤ i) (up : i ≤ j+2) : Slant L X Y i j := by
  let u := i-(2*L+2)
  let v := j-(2*L+2)
  have bounds : 3 ≤ v ∧ v ≤ u ∧ u ≤ v+2 ∧ u+(2*L+2) = i ∧ v+(2*L+2) = j := by
    unfold u v; omega
  have hd' : loc (2*L-1) X u v + 2 ≤ loc (2*L-1) Y v u := by
    have f := diff (2*L-1) X Y i j
    have g := diff (2*L-1) X Y u v
    rw [show u-v=i-j by omega] at g
    omega
  have f := a X Y u v hx hy (by omega) (pos_loc hl hx (by omega) (by omega)) hd'
  have g := d X Y u v hx hy (by omega) (.inl (by unfold condB; omega))
  have k := d X Y (u+2*L) (v+2) hx hy (by omega) (by unfold Front condB; omega)
  unfold Diag at g k
  unfold Slant at f ⊢
  rw [bounds.2.2.2.1,bounds.2.2.2.2] at g
  rw [←g,f,k]
  congr 1 <;> omega

theorem next_slant (hl : 3 ≤ L) (w : Tests L) (a : Slants L n) (d : Diagonals L (n+1)) :
    Slants L (n+1) := by
  intro X Y i j hx hy hn h hd
  have hb : 5 ≤ 2*L-1 := by omega
  by_cases wall : loc (2*L-1) X i j < (2*L-1)+2
  · exact (slant_iff rfl rfl rfl).mpr (stripA hl rfl rfl rfl w h wall hd)
  by_cases deep : j+3 ≤ i
  · apply index_options hl (by omega) (by omega) h (by omega)
    · exact a X Y (i-1) j hx hy (by omega)
        (by unfold loc at *; omega) (far_right hl hx hy (by omega))
    · exact a X Y i (j-1) hx hy (by omega)
        (by simp only [loc,Int.mul_sub,Int.mul_one] at *; omega) (far_right hl hx hy (by omega))
    · exact a X Y (i-1) (j-1) hx hy (by omega)
        (by simp only [loc,Int.mul_sub,Int.mul_one] at *; omega) (far_right hl hx hy (by omega))
  have t := diff (2*L-1) X Y i j
  have ji := right_index hb hx hy (by omega : 2 ≤ Y-X+(2*L-1-2)*(i-j))
  by_cases hi : i ≤ 4*L
  · have li := above_bottom hl hy (by unfold lim; omega : j < lim L) (by omega : 0 ≤ loc (2*L-1) Y j i)
    have lj := above_bottom hl hx (by unfold lim; omega : i < lim L) h
    have hv := full_value hb h (by omega : 0 ≤ loc (2*L-1) Y j i)
    rw [sg_here] at hv
    exact (w X Y i j hx hy ⟨li,by unfold lim; omega⟩ ⟨lj,by unfold lim; omega⟩).1
      hi (.inr (by omega)) (guard_right hl hx hy (by omega)) hv
  exact slant_corner hl a d hx hy hn hd (by omega) ji (by omega)

theorem two_edges_up_to (hl : 3 ≤ L) (w : Tests L) (n : Nat) :
    Slants L n ∧ Diagonals L n := by
  induction n with
  | zero =>
    constructor
    · intro X Y i j hx hy hn h hd
      have prod := Int.mul_le_mul_of_nonneg_left (by omega : i+j ≤ -2) (by omega : 0 ≤ 2*L-1)
      rw [Int.mul_add] at prod
      unfold loc at h hd
      unfold Off at hx hy
      omega
    · intro X Y i j hx hy hn g
      unfold Front condB at g
      omega
  | succ n ih =>
    rw [Int.natCast_succ]
    have diag := next_diag hl w ih.1 ih.2
    exact ⟨next_slant hl w ih.1 diag,diag⟩

theorem two_edges (hl : 3 ≤ L) (w : Tests L) :
    (∀ X Y i j, Off L X → Off L Y → 0 ≤ loc (2*L-1) X i j →
      loc (2*L-1) X i j + 2 ≤ loc (2*L-1) Y j i → Slant L X Y i j) ∧
    (∀ X Y i j, Off L X → Off L Y → condB L i j → Diag L X Y i j) := by
  constructor
  · intro X Y i j hx hy
    exact (two_edges_up_to hl w (i+j+(2*L+2)).toNat).1 X Y i j hx hy (by omega)
  · intro X Y i j hx hy g
    exact (two_edges_up_to hl w (i+j+2*(2*L+2)).toNat).2 X Y i j hx hy (by omega) (.inl g)

theorem full_slant (hl : 3 ≤ L) (e : b = 2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4)
    (w : Tests L) (hx : 0 ≤ x) (hy : x+2 ≤ y) : shiftEq b p r x y := by
  obtain ⟨X,Y,i,j,hX,hY,rfl,rfl⟩ := cover (by omega : 5 ≤ b) x y
  apply (slant_iff e ep er).mp
  subst b
  exact (two_edges hl w).1 X Y i j hX hY hx hy

-- At either exceptional endpoint interchange one unit of the two
-- index directions. The offsets remain valid and the point is unchanged.
theorem band_cover {a : Int} (hb : 5 ≤ b) (ha : 0 ≤ a) (hd : x ≤ y)
    (cap : y ≤ x+(b-2)*(a+1)) :
    ∃ X Y i j, (0 ≤ X ∧ X < b) ∧ (0 ≤ Y ∧ Y < b) ∧
      j ≤ i ∧ i ≤ j+a+1 ∧ x = loc b X i j ∧ y = loc b Y j i := by
  obtain ⟨X,Y,i,j,hX,hY,rfl,rfl⟩ := cover hb x y
  have t := diff b X Y i j
  have hb' : 0 ≤ b-2 := by omega
  by_cases low : i < j
  · have e : i-j = -1 := by
      apply Classical.byContradiction
      intro h
      have := Int.mul_le_mul_of_nonneg_left (by omega : i-j ≤ -2) hb'
      omega
    rw [e] at t
    refine ⟨X+(b-2),Y-(b-2),i+1,j-1,⟨by omega,by omega⟩,⟨by omega,by omega⟩,
      by omega,by omega,?_,?_⟩ <;> simp only [loc,Int.mul_add,Int.mul_sub,Int.mul_one] <;> omega
  by_cases high : i ≤ j+a+1
  · exact ⟨X,Y,i,j,hX,hY,by omega,high,rfl,rfl⟩
  have e : i-j = a+1+1 := by
    apply Classical.byContradiction
    intro h
    have m := Int.mul_le_mul_of_nonneg_left (by omega : a+1+2 ≤ i-j) hb'
    rw [Int.mul_add (b-2) (a+1)] at m
    omega
  rw [e,Int.mul_add (b-2) (a+1),Int.mul_one] at t
  refine ⟨X-(b-2),Y+(b-2),i-1,j+1,⟨by omega,by omega⟩,⟨by omega,by omega⟩,
    by omega,by omega,?_,?_⟩ <;> simp only [loc,Int.mul_add,Int.mul_sub,Int.mul_one] <;> omega

def tier (L a : Int) : Int := if a = 0 then 0 else if a < L-1 then 1 else 2
def startX (L a : Int) := 2*a + (2*L+1)*tier L a

variable {a : Int}

theorem first_band (hl : 3 ≤ L) (e : b = 2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4)
    (w : Tests L) (ha : 0 ≤ a) (hu : a ≤ 2*L-2) (hx : startX L a ≤ x)
    (hd : x ≤ y) (cap : y ≤ x+(b-2)*(a+1)) : shiftEq b (p+r) (p+r) x y := by
  obtain ⟨X,Y,i,j,hX,hY,lo,up,rfl,rfl⟩ := band_cover (by omega : 5 ≤ b) ha hd cap
  have ht : tier L a ≤ j := by
    apply Classical.byContradiction
    intro neg
    have m := Int.mul_le_mul_of_nonneg_left (by omega : j ≤ tier L a-1) (by omega : 0 ≤ b)
    rw [Int.mul_sub,Int.mul_one] at m
    unfold loc startX at hx
    rw [show 2*L+1=b+2 by omega,Int.add_mul] at hx
    omega
  have g : condB L i j := by
    unfold tier at ht
    unfold condB
    (repeat' split at ht) <;> omega
  apply (diag_iff e ep er).mp
  subst b
  exact (two_edges hl w).2 X Y i j hX hY g

theorem first_failure (hl : 3 ≤ L) (e : b = 2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4)
    (w : Window L) (ha : 1 ≤ a) (hu : a ≤ 2*L-2) :
    ¬shiftEq b (p+r) (p+r) (startX L a-1) (startX L a+(b-2)*a) := by
  let i := a+tier L a
  let j := tier L a-1
  have g : failsB L i j := by
    unfold failsB i j tier
    (repeat' split) <;> omega
  have f := (w (2*L-2) 2 i j (by unfold Off; omega) (by unfold Off; omega)
    (by unfold Box lim; unfold failsB at g; omega)
    (by unfold Box lim; unfold failsB at g; omega)).2.2 rfl rfl g
  have xeq : startX L a-1 = loc b (2*L-2) i j := by
    unfold startX loc i j
    rw [show 2*L+1=b+2 by omega,Int.add_mul,Int.mul_sub b,Int.mul_one]
    omega
  have yeq : startX L a+(b-2)*a = loc b 2 j i := by
    unfold startX loc i j
    rw [show 2*L+1=b+2 by omega,Int.add_mul,Int.sub_mul,Int.mul_add b]
    omega
  rw [xeq,yeq,←diag_iff e ep er]
  exact f

theorem global_window (hl : 3 ≤ L) (e : b = 2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4)
    (w : Tests L) : Periodic b p r := by
  refine ⟨fun _ _ => full_slant hl e ep er w,?_⟩
  intro x y hx hd hw
  have last : startX L (b-1) = p := by
    unfold startX tier
    (repeat' split) <;> omega
  apply first_band hl e ep er w (by omega : 0 ≤ b-1) (by omega) (by omega) hd
  rw [show b-1+1=b by omega,Int.sub_mul]
  rw [show 2*L=b+1 by omega,Int.mul_add,Int.mul_one] at er
  omega

end Grundy
