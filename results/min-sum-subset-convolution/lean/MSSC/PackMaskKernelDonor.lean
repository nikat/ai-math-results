import MSSC.PackMaskKernelMotion

/-! On an active address the physical donor differs by exactly the
linear mask motion. Conversely a zero motion preserves every quota
checked by the active test. -/
namespace MSSC.Edition2.Dense.Pattern
open Block Masks Combinations MSSC.Edition2.Suffix

variable {m d r n : Nat} {p : Sheet m d r}

namespace Motion

theorem addr_zero (t : Nat) (i : Fin n) : Little.addr t 0 i = Mask.zeroAddr t := by
  apply (Binary.offset_zero_iff _).mp
  rw [Little.addr,offset_unravel (Little.field _ _ i).isLt]
  simp [Little.field,Binary.part]

theorem source_eq (fmt : p.Format) {c : Fin p.cells} {a : Mask.Addr p.L.t}
    (ok : ones m (p.E a c) = p.L.need) (u : Fin p.cuts) :
    p.wholeX (p.X a c u) = put (p.order (p.split c)) (p.E a c) (p.U u) :=
  p.cutX_spec (p.split c) a (p.cell c).wI (p.cell c).wJ
    (Nat.add_sub_of_le fmt.front).symm ok (unrank_ones u.isLt)

theorem letter_donor (fmt : p.Format) {c : Fin p.cells} {a : Mask.Addr p.L.t}
    (ok : ones m (p.E a c) = p.L.need) (u : Fin p.cuts) :
    (p.wholeX (p.X a c u)).val =
      (p.wholeX (p.X (Mask.zeroAddr _) c u)).val ^^^ (letter p c a).val := by
  have e : p.E (Mask.zeroAddr _) c = (p.cell c).I := by
    simp only [Sheet.E,Sheet.donor,Join.change,shift_zero p (p.split c),Nat.zero_and,Nat.xor_zero]
  have zero : ones m (p.E (Mask.zeroAddr _) c) = p.L.need := by rw [e,(p.cell c).aI]
  have b : delta p c a < 2^m := Join.change_lt (p.cell c).wJ _
  rw [source_eq fmt ok,source_eq fmt zero,e,letter]
  simp only [put]
  rw [← (p.order _).push_linear,packed_xor (p.cell c).wI b,Nat.xor_zero]
  rfl

theorem local_donor (fmt : p.Format) {c : p.Tests n} {a : Nat}
    (ok : p.accepts a c) (u : p.Cuts n) :
    p.maskX (p.source a c u) = p.maskX (p.source 0 c u) ^^^ letters p c a := by
  apply binary_xor
  intro i
  rw [Sheet.source,Sheet.source,addr_zero]
  exact letter_donor fmt (ok i) _

theorem push_zero {o : Order n} {x : Nat} (small : x < 2^n) (h : o.push x = 0) : x = 0 := by
  have eq := o.pull_push (Nat.two_pow_pos n)
  rw [o.push_linear.zero] at eq
  rw [← o.pull_push small,h,eq]

theorem letters_zero {c : p.Tests n} {a : Nat} (h : letters p c a = 0) (i : Fin n) :
    delta p (c i) (Little.addr p.L.t a i) = 0 := by
  have e := congrArg (fun x => (Little.field (m+d) x i).val) h
  simp only [letters,Little.field_binary] at e
  simp only [letter,put,Little.field,Binary.part,Nat.mul_zero,Nat.add_zero,
    Nat.zero_div,Nat.zero_mod] at e
  apply push_zero _ e
  exact Nat.lt_of_lt_of_le (Join.change_lt (p.cell (c i)).wJ _)
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m d))

theorem atMask_zero (v : Pattern p) {x a : Nat} (hx : x < 2^v.z.n)
    (ha : a < 2^((m+d)*v.b)) (h : v.atMask x 0 0 a = 0) : x = 0 ∧ a = 0 := by
  have size : v.combine x 0 0 a < 2^v.n :=
    combine_lt hx (combine_lt (Nat.two_pow_pos _) (combine_lt (Nat.two_pow_pos _) ha))
  have z := push_zero (o:=v.perm) size h
  simpa only [combine,Nat.zero_add,Nat.add_eq_zero_iff,Nat.mul_eq_zero,
    Nat.ne_of_gt (Nat.two_pow_pos _),false_or] using z

end Motion

variable (v : Pattern p)

theorem donor_motion (fmt : p.Format) {c : v.Place} {a : v.Address}
    (ok : v.active c a) (u : v.Part) :
    v.donor c a u = v.A c u ^^^ v.maskMotion c a.val := by
  have frozen : 2^v.f-1 < 2^v.f := by have := Nat.two_pow_pos v.f; omega
  rw [donor,A,first,first,maskMotion,
    Motion.atMask_xor v (v.front c).wI (Join.change_lt (v.front c).wJ _)
      (v.fits c u).1 frozen,Motion.local_donor fmt ok.2]
  rfl

theorem stationary {c : v.Place} (a : v.Address) (h : v.maskMotion c a.val = 0) :
    v.active c a := by
  obtain ⟨x,y⟩ := Motion.atMask_zero v (Join.change_lt (v.front c).wJ _)
    (Little.small ..) h
  constructor
  · rw [physical,x,Nat.xor_zero,(v.front c).aI]
  · intro i
    have z := Motion.letters_zero (p:=p) (c:=v.blocks c) (a:=v.localCode a.val) y i
    rw [Sheet.E,Sheet.donor,show Join.change m _ _ = 0 from z,Nat.xor_zero,Cell.aI]

end MSSC.Edition2.Dense.Pattern
