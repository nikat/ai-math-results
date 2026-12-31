import MSSC.PackJoinQuota

/-! Exact inverse for all matched records. -/
namespace MSSC.Edition2.Masks.Join.Slice
open Covering.Quota

variable {p : Slice} {x y e o j : Nat}

theorem encodeL (hx : x < 2^p.n) (sub : Sub p.n x (vacant p.n p.d p.k))
    (a : ones p.n (first p.d p.k x) = p.i) (b : ones p.n (other p.n p.d p.k x) = p.l) :
    let idx := number p.n (vacant p.n p.d p.k) p.u x
    idx < p.left ∧ p.X idx = x := by
  rw [← union_count (left_union sub)] at a
  rw [← union_count (other_union sub)] at b
  have size := union_count sub.difference
  change p.h + ones p.n x = p.i at a
  change p.h + _ = p.l at b
  have wt : ones p.n x = p.u := by unfold u;omega
  have ok : Fits p.n (vacant p.n p.d p.k) p.u x := ⟨hx,sub,wt⟩
  have one : p.h+p.u=p.i := by omega
  have two : p.h+(p.r-p.u)=p.l := by unfold r;omega
  rw [left,ite_eq_left one,ite_eq_left two]
  exact ⟨ok.index,ok.restore⟩

theorem encodeR (hy : y < 2^p.n) (sub : Sub p.n y (mobile p.n p.d p.k))
    (a : ones p.n (second p.n p.d p.k y) = p.j) :
    let idx := number p.n (mobile p.n p.d p.k) p.v y
    idx < p.right ∧ p.Y idx = y := by
  rw [← union_count (right_union sub)] at a
  change p.b + ones p.n y = p.j at a
  have wt : ones p.n y = p.v := by unfold v;omega
  have ok : Fits p.n (mobile p.n p.d p.k) p.v y := ⟨hy,sub,wt⟩
  have one : p.b+p.v=p.j := by omega
  rw [right,ite_eq_left one]
  exact ⟨ok.index,ok.restore⟩

theorem restore (he : e < 2^p.n) (ho : o < 2^p.n) (hj : j < 2^p.n)
    (ae : ones p.n e = p.i) (ao : ones p.n o = p.l) (aj : ones p.n j = p.j)
    (dis : Apart p.n o j) (m : e = remainder p.n o j ^^^ change p.n p.d j)
    (key : p.k = keyLeft p.n p.d e o) :
    p.leftNo e < p.left ∧ p.rightNo j < p.right ∧
      p.E (p.leftNo e) = e ∧ p.O (p.leftNo e) = o ∧ p.J (p.rightNo j) = j := by
  have facts := inverse he ho hj dis m
  dsimp only at facts
  rw [← key] at facts
  obtain ⟨a,b,c,f,g⟩ := facts
  have left := encodeL (p:=p) (leftIndex_lt he p.d) a (c.symm ▸ ae) (f.symm ▸ ao)
  have right := encodeR (p:=p) (rightIndex_lt hj p.d) b (g.symm ▸ aj)
  exact ⟨left.1,right.1,(congrArg (first p.d p.k) left.2).trans c,
    (congrArg (other p.n p.d p.k) left.2).trans f,
    (congrArg (second p.n p.d p.k) right.2).trans g⟩

end MSSC.Edition2.Masks.Join.Slice
