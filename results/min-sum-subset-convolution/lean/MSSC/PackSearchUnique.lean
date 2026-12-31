import MSSC.PackSearchInverse

/-! Recover the entire key and then both mixed-radix row numbers
from the cell, address and cut. -/
namespace MSSC.Edition2.Dense.SearchKey
open Block Masks Join Kron Covering.Quota

variable {m d r : Nat} {p : Sheet m d r} {v : Pattern p}
    {w u : SearchKey v} {x : w.L} {y : w.R} {j : u.L} {k : u.R}
    {cap : p.L.need+p.L.q ≤ m}

theorem head_unique (eq : w.head x y = u.head j k) (a : w.a = u.a) :
    w.outer = u.outer ∧ (w.entry x).val = (u.entry j).val ∧ (w.column y).val = (u.column k).val := by
  have l : cell_coordinates v.z (v.delta w.a.val) (w.head x y) =
      (w.outer.val,(w.entry x).val,(w.column y).val) :=
    coordinates_cell v.z _ w.outer _ _
  have r : cell_coordinates v.z (v.delta u.a.val) (u.head j k) =
      (u.outer.val,(u.entry j).val,(u.column k).val) :=
    coordinates_cell v.z _ u.outer _ _
  rw [eq,a,r,Prod.mk.injEq,Prod.mk.injEq] at l
  exact ⟨Fin.ext l.1.symm,l.2.1.symm,l.2.2.symm⟩

theorem piece_unique {s t : Mask.Addr p.L.t} {i i' : Fin r} {o o' : Fin (2^m)}
    {a : Fin (p.tile s o).left} {b : Fin (p.tile s o).right}
    {a' : Fin (p.tile t o').left} {b' : Fin (p.tile t o').right}
    (eq : p.tileCell cap s i o a b = p.tileCell cap t i' o' a' b') (same : s=t) :
    i=i' ∧ o=o' ∧ a.val=a'.val ∧ b.val=b'.val := by
  subst t
  exact p.tileInj eq

theorem ordinary_at (w : SearchKey v) (cap : p.L.need+p.L.q ≤ m) (x : w.L) (y : w.R) :
    (rightFin (w.place cap x y),leftFin (w.cut x)) = w.ordinary x := by
  simp only [place,cut,rightFin_pairFin,leftFin_pairFin]

theorem unique (hc : w.place cap x y = u.place cap j k) (ha : w.a = u.a)
    (hz : w.cut x = u.cut j) :
    w = u ∧ x.val = j.val ∧ y.val = k.val := by
  have h := congrArg v.front hc
  rw [first_cell,first_cell] at h
  have e := head_unique h ha
  have l := congrArg v.blocks hc
  rw [local_cells,local_cells] at l
  have g (i : Fin v.b) := piece_unique (p:=p) (cap:=cap) (s:=w.addr i) (t:=u.addr i)
    (i:=w.splits i) (i':=u.splits i) (o:=w.inner i) (o':=u.inner i)
    (a:=w.X x i) (a':=u.X j i) (b:=w.Y y i) (b':=u.Y k i)
    (congrFun l i) (by rw [addr,addr,ha])
  have c := congrArg v.localCuts hz
  rw [local_cuts,local_cuts] at c
  have m := w.ordinary_at cap x y
  rw [hc,hz,u.ordinary_at] at m
  have f := suffix_inj m.symm
  have same : w=u := by
    apply SearchKey.ext
    · exact Fin.ext (Nat.succ.inj (congrArg Fin.val ha))
    · exact funext fun i => (g i).1
    · exact e.1
    · exact funext fun i => (g i).2.1
    · exact f.1
    · exact c
  subst u
  have A : w.X x = w.X j := funext fun i => Fin.ext (g i).2.2.1
  have B : w.Y y = w.Y k := funext fun i => Fin.ext (g i).2.2.2
  have l1 := congrArg (Radix.index (u:=w.lhs)) A
  have l2 := congrArg (Radix.index (u:=w.rhs)) B
  rw [X,X,Radix.index_unindex,Radix.index_unindex] at l1
  rw [Y,Y,Radix.index_unindex,Radix.index_unindex] at l2
  have eq {a b : Nat} {x y : Fin (a*b)} (l : leftFin x = leftFin y)
      (r : rightFin x = rightFin y) : x=y := by
    rw [← pairFin_eta x,l,r,pairFin_eta]
  exact ⟨rfl,congrArg Fin.val (eq (eq (Fin.ext e.2.1) l1) f.2),
    congrArg Fin.val (eq (Fin.ext e.2.2) l2)⟩

theorem exact (v : Pattern p) (cap : p.L.need+p.L.q ≤ m) : (allKeys v cap).Exact := by
  refine ⟨fun i => Nat.succ_ne_zero _,fun _ _ _ => cover cap _ _ _,?_⟩
  rintro ⟨i,x,y⟩ ⟨j,k,l⟩ eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  obtain ⟨e,g⟩ := Prod.mk.inj b
  obtain ⟨key,xx,yy⟩ := unique (w:=get i) (u:=get j) (x:=x) (y:=y) (j:=k) (k:=l)
    (cap:=cap) a e g
  have ij : i=j := (index_get (v:=v) i).symm.trans
    ((congrArg index key).trans (index_get (v:=v) j))
  subst j
  have xx' : x=k := Fin.ext xx
  have yy' : y=l := Fin.ext yy
  rw [xx',yy']

end MSSC.Edition2.Dense.SearchKey
