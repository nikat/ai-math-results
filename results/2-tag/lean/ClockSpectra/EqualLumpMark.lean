import ClockSpectra.EqualLumpCore

/-!
# A halving invariant for repeated simultaneous concentration

The order map on the two rows is fixed. Its action on differences
of positions is multiplication by -1, 0 or 1. Subtracting a signed
multiple of that difference removes the inhomogeneous term.
-/
namespace ClockSpectra.EqualLump
open DoubleLump
open Profile (Rules)
variable {P : Rules} {f : Frame} {s : Order} {a : Rows}

def pos (r : Row) : Int := 2*r.l + (r.z.toNat : Int)
def delta (s : Order) (a : Rows) (i : Bool) := pos (a (!(s i))) - pos (a (s i))
def gap (P : Rules) (f : Frame) (s : Order) (a : Rows) (i : Bool) : Int :=
  (H P f (s i) : Int) + (a i).m + delta s a i
def bias (s : Order) : Int := ((s true).toNat : Int) - (s false).toNat
def slope (P : Rules) (f : Frame) (s : Order) (a : Rows) (i : Bool) : Int :=
  3 * gap P f s a i - 2 * (mass P f : Int)
def mark (P : Rules) (f : Frame) (s : Order) (a : Rows) (i : Bool) :=
  (2*bias s-1)*slope P f s a i - 6*bias s*delta s a i

variable (h : Valid P f) (t : Together P f s a)
include h in
theorem parity_gap (s : Order) (a : Rows) (i : Bool) :
    aligned P f s a i ↔ gap P f s a i % 2 = 0 := by
  have e : switch P f s a i = decide ((H P f (s i)+(a i).m)%2=1) := by
    simp [switch,root,parity,expand_add,expand_C h.copy,H];rfl
  rw [aligned,e,gap,delta,pos,pos]
  cases (a (s i)).z <;> cases (a (!(s i))).z <;> simp <;> omega

theorem delta_next (P : Rules) (f : Frame) (s : Order) (a : Rows) (i : Bool) :
    delta s (descend P f s a) i = bias s * delta s a i := by
  have e (j : Bool) : pos (descend P f s a j) = pos (a (s j)) := rfl
  rw [delta,e,e,bias,delta]
  generalize s i = b
  cases b <;> cases hx : s false <;> cases hy : s true <;> simp [hx,hy] <;> omega

include h t in
theorem scale_gap (i : Bool) (ha : aligned P f s a i) :
    2 * gap P (down f s a) s (descend P f s a) i =
      gap P f s a i + 2*(mass P f : Int) + 2*delta s (descend P f s a) i := by
  have hc := child_size P (f (s i) ++ C (a i).m) (a (s i)).z
  rw [child_add,child_C h.copy,(t _).onRow,
    show root P (f (s i) ++ C (a i).m) = switch P f s a i from rfl,
    show ((a (s i)).z ^^ switch P f s a i) = (a (!(s i))).z from ha,
    expand_add,expand_C h.copy] at hc
  change 2 * (pad _ (down f s a (s i)) _ ++ C (mid P f s a i (a (s i)).z)).length + _ =
    (expand P (f (s i)) ++ C (a i).m).length + _ at hc
  simp only [pad,List.length_append,C_len] at hc
  rw [gap,gap,(valid_down h s a).eq,down_E h]
  have he : (expand P (f (s i))).length = H P f (s i) := rfl
  rw [he] at hc
  have hd : (descend P f s a i).m =
      (a (s i)).u + mid P f s a i (a (s i)).z + (a (!(s i))).l := rfl
  rw [hd]
  unfold delta pos
  cases hz : (a (s i)).z <;> cases hk : (a (!(s i))).z <;>
    simp only [hz,hk,Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false] at hc ⊢ <;> omega

include h t in
theorem half_mark (i : Bool) (ha : aligned P f s a i) :
    2 * mark P (down f s a) s (descend P f s a) i = mark P f s a i := by
  have hs : 2*slope P (down f s a) s (descend P f s a) i =
      slope P f s a i + 6*delta s (descend P f s a) i := by
    have he := scale_gap h t i ha
    rw [slope,slope,show mass P (down f s a) = mass P f + mass P f by
      rw [mass,down_E h,down_E h]]
    omega
  have hd := delta_next P f s a i
  unfold mark
  have casesB : bias s = -1 ∨ bias s = 0 ∨ bias s = 1 := by
    unfold bias;cases s true <;> cases s false <;> decide
  rcases casesB with e|e|e <;> rw [e] at hd ⊢ <;> omega

include h in
theorem mark_even (s : Order) (a : Rows) (i : Bool) :
    aligned P f s a i ↔ mark P f s a i % 2 = 0 := by
  rw [parity_gap h,mark,slope,bias]
  cases s true <;> cases s false <;> simp <;> omega

def size (P : Rules) (f : Frame) (s : Order) (a : Rows) :=
  (mark P f s a false).natAbs + (mark P f s a true).natAbs

include h t in
theorem shrink (ha : ∀ i, aligned P f s a i) :
    2 * size P (down f s a) s (descend P f s a) = size P f s a := by
  have e := half_mark h t false (ha false)
  have e' := half_mark h t true (ha true)
  unfold size;omega

include h in
theorem all_of_zero (s : Order) (a : Rows) (hz : size P f s a = 0) :
    ∀ i, aligned P f s a i := by
  intro i
  rw [mark_even h]
  unfold size at hz
  cases i <;> omega
end ClockSpectra.EqualLump
