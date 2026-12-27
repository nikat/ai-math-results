import Generate

namespace Grundy.Pack
set_option autoImplicit false
set_option maxHeartbeats 2000000

def Frame.right (f : Frame) (s : Nat) : Frame := ⟨f.row.right s, f.mask >>> s⟩
def Frame.diff (f g : Frame) : Nat := (f.row.diff g.row) ||| (f.mask ^^^ g.mask)
def Frame.agree (f g : Frame) (m : Nat) := (f.diff g &&& m == 0)
def frame (l : Nat) (t : Tree) (i : Nat) : Frame := ⟨t.get i,live l (pitch l) i⟩
def sampleAt (l : Nat) (t : Tree) (x y i j : Nat) :=
  (frame l t i).read (pos (pitch l) j x y)

theorem Frame.shift (f : Frame) (s n : Nat) :
    (f.right s).read n = f.read (s+n) := by
  simp [Frame.read,Frame.right,Row.right,Nat.testBit_shiftRight]

theorem Frame.eq_of {f g : Frame} {m n : Nat} (h : f.agree g m = true)
    (e : m.testBit n = true) : f.read n = g.read n := by
  have d := clean_bit h e
  simp only [Frame.diff,Nat.testBit_or,Nat.testBit_xor,Bool.or_eq_false_iff] at d
  have z := diff_bit d.1
  have w : f.mask.testBit n = g.mask.testBit n := by
    have a := d.2
    revert a
    generalize f.mask.testBit n = p
    generalize g.mask.testBit n = q
    cases p <;> cases q <;> decide
  unfold Row.bits at z
  rw [Prod.mk.injEq] at z
  unfold Frame.read
  rw [w,z.1,z.2]

def triangle (d a b : Nat) := tile d (fun y => low (y+b+1-a)) 7 0
def patch (d k m : Nat) := (m &&& low (sq d)) <<< (k*sq d)
def aMask (l d i : Nat) :=
  low ((i-1)*sq d) |||
  (if i=0 then 0 else patch d (i-1) (triangle d 5 (2*l))) |||
  patch d i (triangle d 2 0)

def bMask (l d i : Nat) :=
  seg ((max 12 (i+1-2*l))*sq d) ((min (i+2*l) (side l-(2*l+2)))*sq d)

def testA (l : Nat) (t : Tree) (i : Nat) :=
  let d := pitch l
  let f := frame l t i
  if i + 2*l < side l then
    f.agree ((frame l t (i+2*l)).right (2*sq d))
      (aMask l d i &&& f.mask &&& guardX l d)
  else true

def testB (l : Nat) (t : Tree) (i : Nat) :=
  let d := pitch l
  if 12 ≤ i ∧ i + (2*l+2) < side l then
    (frame l t i).agree ((frame l t (i+(2*l+2))).right ((2*l+2)*sq d))
      (bMask l d i &&& guardX l d)
  else true

def testAll (l : Nat) (t : Tree) (i : Nat) :=
  checkRow l t i && testA l t i && testB l t i

theorem fits {l : Nat} (a : 3 ≤ l) (b : l ≤ 51) : Fits l (pitch l) := by
  unfold Fits pitch nx
  split <;> omega

variable {l d i j x y : Nat}
theorem aMask_bit (hf : Fits l d) (hx : x < nx l) (hy : y < nx l)
    (h : j+2 ≤ i ∨ (i=j+1 ∧ x+5 ≤ y+2*l) ∨ (i=j ∧ x+2 ≤ y)) :
    (aMask l d i).testBit (pos d j x y) = true := by
  have hx' := Nat.lt_of_lt_of_le hx hf.2.2.1
  have hy' := Nat.lt_of_lt_of_le hy hf.2.2.1
  have hxy := inside hx' hy'
  have h7 : y < 2^7 := by have := hf.2.2.2; omega
  unfold aMask pos
  rw [Nat.testBit_or,Nat.testBit_or]
  rcases h with h|⟨h,k⟩|⟨h,k⟩
  · rw [low_bit,decide_eq_true ((chunk_lt hxy j _).mpr (show j < i-1 by omega))]
    simp
  · rw [if_neg (by omega : ¬ i=0),patch,piece_bit _ _ _ _ _ hxy,triangle,
        tile_bit _ _ _ _ _ _ hx' h7,low_bit _ x,decide_eq_true (by omega : j=i-1),
        decide_eq_true (by omega : x < 0+y+2*l+1-5)]
    simp
  · unfold patch triangle
    rw [piece_bit _ _ _ i _ hxy,tile_bit _ _ _ _ _ _ hx' h7,low_bit _ x,
      decide_eq_true (by omega : j=i),decide_eq_true (by omega : x < 0+y+0+1-2)]
    simp

theorem bMask_bit (hf : Fits l d) (hx : x < nx l) (hy : y < nx l)
    (h : 12 ≤ j ∧ i < j+2*l ∧ j < i+2*l ∧ j+(2*l+2) < side l) :
    (bMask l d i).testBit (pos d j x y) = true := by
  have xy := inside (Nat.lt_of_lt_of_le hx hf.2.2.1) (Nat.lt_of_lt_of_le hy hf.2.2.1)
  rw [bMask,pos,chunk_seg xy]; exact decide_eq_true (by omega)

theorem batch_spec {f : Nat → Bool} {s n : Nat} (h : batch f s n = true) :
    ∀ i, s ≤ i → i < s+n → f i = true := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    rw [batch,Bool.and_eq_true] at h
    intro i a b
    by_cases e : i=s+n
    · rw [e]; exact h.1
    exact ih h.2 i a (by omega)
end Grundy.Pack
