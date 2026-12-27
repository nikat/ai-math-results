import GapCheck
import Certified
namespace Grundy.Pack
set_option maxHeartbeats 2100000
set_option autoImplicit false

variable {x y z i j c n : Nat} {a b u v : Bool}

theorem short_bit (n z j x : Nat) (hx : x < stepSize) (hj : j < 49*n) :
    (shorten n z).testBit (x+j*stepSize) =
    z.testBit (x+(j+2*(j/49))*stepSize) := by
  change x < 10201 at hx
  induction n generalizing j z with
  | zero => omega
  | succ k ih =>
    rw [shorten]
    by_cases h : j < 49
    · rw [join_left _ _ _ _ ((chunk_lt (d:=stepSize) hx j 49).mpr h),
          show j/49=0 by omega]
      simp
    · rw [join_right _ _ _ _ (by unfold stepSize sq; omega),
          show x+j*stepSize-49*stepSize=x+(j-49)*stepSize by unfold stepSize sq; omega,
          ih _ (j-49) (by omega),Nat.testBit_shiftRight]
      congr 1
      unfold stepSize sq
      omega

theorem align_bit (z j x : Nat) (hx : x < stepSize) (hj : j < 304) :
    (align z).testBit (x+j*stepSize) = z.testBit (x+grow j*stepSize) := by
  unfold align
  by_cases h : j < 10
  · rw [join_left _ _ _ _ ((chunk_lt hx j 10).mpr h),show grow j=j by unfold grow; omega]
  · rw [join_right _ _ _ _ (by change x < 10201 at hx; unfold stepSize sq; omega),
        show x+j*stepSize-10*stepSize=x+(j-10)*stepSize by unfold stepSize sq; omega,
        short_bit _ _ _ _ hx (by omega),Nat.testBit_shiftRight]
    congr 1
    unfold stepSize sq grow
    omega

theorem aligned_read (f : Frame) (hx : x < stepSize) (hj : j < 304) :
    (aligned f).read (x+j*stepSize) = f.read (x+grow j*stepSize) := by
  simp only [Frame.read,aligned,align_bit _ _ _ hx hj]

theorem stretch_bit (m : Nat) (hx : x < stepSize) (hj : j < 304) :
    (stretch m).testBit (x+j*stepSize) = m.testBit (x+mark j*stepSize) := by
  rw [stretch,Nat.testBit_and,low_bit,decide_eq_true ((chunk_lt hx _ _).mpr hj),Bool.and_true]
  by_cases h : j < 10
  · rw [join_left _ _ _ _ ((chunk_lt hx _ _).mpr h),copies_bit _ _ _ _ _ hx (by omega),
        show mark j=0 by unfold mark; omega]
    simp
  · have hc : x+mark j*stepSize < 49*stepSize :=
      (chunk_lt hx _ _).mpr (by unfold mark; omega)
    rw [join_right _ _ _ _ (by change x < 10201 at hx; unfold stepSize sq; omega)]
    rw [show x+j*stepSize-10*stepSize =
        x+mark j*stepSize+((j-10)/49)*(49*stepSize) by unfold stepSize sq mark; omega,
        copies_bit _ _ _ _ _ hc (by omega)]

theorem slice_bit (hx : x < 97) (hy : y < 97)
    (ha : minX c a ≤ x ∧ x < maxX c a) (hb : minX c b ≤ y ∧ y < maxX c b)
    (hv : splitAt (mark j) c v = true) :
    (slice a b v c).testBit (x+y*101+mark j*stepSize) = true := by
  have hx' : x < 101 := by omega
  have hy' : y < 101 := by omega
  have hxy : x+y*101 < stepSize := inside hx' hy'
  have h : mark j < 49 := by unfold mark; omega
  simp only [slice,Nat.testBit_and,copies_bit stepSize _ 6 (mark j) _ hxy (by omega),
    rect_bit hx' hy' (by decide),decide_eq_true (And.intro ha.1 (And.intro ha.2 hb)),Bool.true_and]
  cases v
  · simp only [splitAt,Bool.false_eq_true,if_false,decide_eq_true_eq] at hv
    simp only [Bool.false_eq_true,if_false,low_bit,decide_eq_true_eq]
    exact (chunk_lt hxy _ _).mpr (by omega)
  · simp only [splitAt,if_true,decide_eq_true_eq] at hv
    simp only [if_true,chunk_seg hxy,decide_eq_true_eq]
    exact ⟨hv,h⟩

theorem union_bit (p : Nat) (hu : splitAt z c u = true) (hc : c < n)
    (h : (slice a b v c).testBit p = true) :
    (unionOf z a b u v n).testBit p = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [unionOf]
    by_cases eq : c=n
    · subst n
      rw [if_pos hu,Nat.testBit_or,h,Bool.or_true]
    · split
      · rw [Nat.testBit_or,ih (by omega),Bool.true_or]
      exact ih (by omega)

theorem choices {f : Bool → Bool} (h : both f = true) (z : Bool) : f z = true := by
  rw [both,Bool.and_eq_true] at h
  cases z
  · exact h.1
  · exact h.2

theorem sample_gap {p q : Tree} (ch : checkGap p q i = true)
    (hx : x < 97) (hy : y < 97) (hj : j < 304) (hc : c < 43)
    (ha : minX c a ≤ x ∧ x < maxX c a) (hb : minX c b ≤ y ∧ y < maxX c b)
    (hu : splitAt (mark i) c u = true) (hv : splitAt (mark j) c v = true) :
    sampleAt 49 p x y i j = sampleAt 51 q (x+offset a) (y+offset b)
      (grow i+jump u) (grow j+jump v) := by
  unfold checkGap at ch
  have f := choices (choices (choices (choices ch u) a) b) v
  have hxy : x+y*101 < stepSize := by change x+y*101 < 10201; omega
  have hm := union_bit _ hu hc (slice_bit hx hy ha hb hv)
  unfold includeCase at f
  have e := Frame.eq_of f ((stretch_bit _ hxy hj).trans hm)
  rw [aligned_read _ hxy hj,Frame.shift] at e
  unfold sampleAt
  rw [show pitch 49=101 by decide,show pitch 51=101 by decide]
  unfold pos
  refine e.trans ?_
  congr 1
  unfold shiftBy stepSize sq
  omega
end Grundy.Pack
