import Bits
namespace Grundy.Pack
set_option autoImplicit false
set_option maxHeartbeats 1700000

def nx (l : Nat) := 2*l-1
def side (l : Nat) := max (6*l+10) (4*l+20)
def pitch (l : Nat) := if l = 49 then 101 else nx l
def Fits (l d : Nat) : Prop := 3 ≤ l ∧ l ≤ 51 ∧ nx l ≤ d ∧ d ≤ 101

def rect (d xl xr yl yr : Nat) :=
  (copies d (seg xl xr) 7 &&& seg (yl*d) (yr*d))
def allXY (d xl xr yl yr : Nat) :=
  copies (sq d) (rect d xl xr yl yr) 9

theorem rect_bit {d x y : Nat} (hx : x < d) (hy : y < d) (hd : d ≤ 101)
    (a b c e : Nat) :
    (rect d a b c e).testBit (x+y*d) = decide (a ≤ x ∧ x < b ∧ c ≤ y ∧ y < e) := by
  rw [rect,Nat.testBit_and,copies_bit _ _ _ _ _ hx (by omega),seg_bit,chunk_seg hx]
  simp [Bool.and_assoc]

theorem allXY_bit {d x y j : Nat} (hx : x < d) (hy : y < d) (hd : d ≤ 101)
    (hj : j < 512) (a b c e : Nat) :
    (allXY d a b c e).testBit (pos d j x y) = decide (a ≤ x ∧ x < b ∧ c ≤ y ∧ y < e) := by
  rw [allXY,pos,copies_bit _ _ _ _ _ (inside hx hy) hj,rect_bit hx hy hd]

-- X + b J meets a row-dependent lower bound. At most one block is partial.
def wallX (d b w u : Nat) : Nat :=
  let k := u / b
  let a := copies d (seg (u%b) d) 7
  seg ((k+1)*sq d) (w*sq d) ||| ((a &&& low (sq d)) <<< (k*sq d))

def wallY (d w v : Nat) : Nat :=
  if v = 0 then low (w*sq d)
  else tile (sq d) (fun j => seg ((v-2*j)*d) (sq d)) 9 0

def live (l d i : Nat) :=
  let b := nx l
  let h := 10*(b+2)
  wallX d b (side l) (h-2*i) &&& wallY d (side l) (h-b*i) &&& low (side l * sq d)

variable {d b x y i j l w : Nat}

theorem wallX_bit (hb : 0 < b) (hx : x < b) (hbd : b ≤ d) (hy : y < d)
    (hd : d ≤ 101) (hj : j < w) (u : Nat) :
    (wallX d b w u).testBit (pos d j x y) = decide (u ≤ x+b*j) := by
  have hx' : x < d := by omega
  have h := inside hx' hy
  have a := Nat.div_add_mod u b
  have e := Nat.mod_lt u hb
  simp only [pos,wallX,Nat.testBit_or,chunk_seg h,piece_bit _ _ _ _ _ h,
    copies_bit d _ 7 y x hx' (by omega),seg_bit]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq]
  rcases Nat.lt_trichotomy j (u/b) with lt|eq|gt
  · have t := Nat.mul_le_mul_left b (show j+1 ≤ u/b by omega)
    rw [Nat.mul_succ] at t
    omega
  · rw [eq]; omega
  · have t := Nat.mul_le_mul_left b (show u/b+1 ≤ j by omega)
    rw [Nat.mul_succ] at t
    omega

theorem wallY_bit (hx : x < d) (hy : y < d) (hj : j < w) (hw : w ≤ 512) (v : Nat) :
    (wallY d w v).testBit (pos d j x y) = decide (v ≤ y+2*j) := by
  have h := inside hx hy
  unfold wallY pos
  split
  · rw [low_bit]
    exact decide_eq_decide.mpr (by have := (chunk_lt h j w).mpr hj; omega)
  · rw [tile_bit _ _ _ _ _ _ h (by omega),Nat.zero_add]
    unfold sq
    rw [chunk_seg hx]
    exact decide_eq_decide.mpr (by omega)

def onBoard (l i j x y : Nat) :=
  10*(nx l+2) ≤ x+2*i+nx l*j ∧ 10*(nx l+2) ≤ y+nx l*i+2*j

theorem live_bit (hf : Fits l d) (hx : x < nx l) (hy : y < nx l) (hj : j < side l) :
    (live l d i).testBit (pos d j x y) = true ↔ onBoard l i j x y := by
  have hx' := Nat.lt_of_lt_of_le hx hf.2.2.1
  have hy' := Nat.lt_of_lt_of_le hy hf.2.2.1
  have hw : side l ≤ 512 := by unfold side; have := hf.2.1; omega
  have h := (chunk_lt (inside hx' hy') j _).mpr hj
  simp only [live,Nat.testBit_and,wallX_bit (by omega : 0 < nx l) hx hf.2.2.1 hy'
    hf.2.2.2 hj,wallY_bit hx' hy' hj hw,low_bit, Bool.and_eq_true,decide_eq_true_eq]
  unfold pos onBoard
  omega

def guardX (l d : Nat) :=
  if d = nx l then low (side l*sq d) else allXY d 0 (nx l) 0 (nx l)

theorem guardX_bit (hf : Fits l d) (hx : x < nx l) (hy : y < nx l) (hj : j < side l) :
    (guardX l d).testBit (pos d j x y) = true := by
  have hx' := Nat.lt_of_lt_of_le hx hf.2.2.1
  have hy' := Nat.lt_of_lt_of_le hy hf.2.2.1
  have hw : side l ≤ 512 := by unfold side; have := hf.2.1; omega
  unfold guardX
  split
  · exact (low_bit _ _).trans (decide_eq_true ((chunk_lt (inside hx' hy') j _).mpr hj))
  · rw [allXY_bit hx' hy' hf.2.2.2 (by omega : j < 512)]
    exact decide_eq_true (by omega)
end Grundy.Pack
