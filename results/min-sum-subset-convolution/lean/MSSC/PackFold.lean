import MSSC.PackFoldRun

/-! Polynomially many updates of a polynomial-width integer. This is
a read-only expression, so it can be used to calculate an indirect
address before a subsequent store. -/
namespace MSSC.Edition2
open RAM RAM.Flow
variable {I : Type} {S : Scope I} {k : I → Nat} {d : I → Nat → Int}

theorem Read.fold (count : Reads S k) (poly : Poly S.n k)
    (initial : Read S (fun x => d x 0))
    (step : Read (S.fold k d) (fun a => d a.1 (a.2.val+1))) :
    Read S (fun x => d x (k x)) := by
  intro P
  obtain ⟨i,hi,run⟩ := initial P
  obtain ⟨j,hj,read⟩ := count (P.up 1)
  obtain ⟨l,hl,next⟩ := step (P.fold k d)
  change P.r+3 < l at hl
  refine ⟨max (max i j) l,by omega,?_⟩
  intro b hb
  obtain ⟨c,F,hF,ev⟩ := run b (by omega)
  obtain ⟨a,T,hT,ea⟩ := read b (by omega)
  obtain ⟨body,G,⟨q,hq⟩,eu⟩ := next b (by omega)
  let A := fun x => F x+T x+(S.n x+2)^q+(b+2)
  have sm : Poly S.n A :=
    ((hF.add hT).add (show Poly S.n (fun x => (S.n x+2)^q) from ⟨q,fun _ => Nat.le_refl _⟩)).add
      (Poly.const _ _)
  let V := fun x => A x+(A x+8)*k x
  refine ⟨.seq c (.seq a (.seq (.op (.literal (P.r+2) 0)) (foldCmd P.r body))),
    V,sm.add ((sm.add (Poly.const _ _)).mul poly),?_⟩
  intro x
  have width : A x ≤ V x := Nat.le_add_right ..
  have small : F x ≤ A x := by unfold A; omega
  have dim : T x ≤ A x := by unfold A; omega
  have full (j : Fin (k x)) : G ⟨x,j⟩ ≤ A x :=
    Nat.le_trans (hq ⟨x,j⟩) (show (S.n x+2)^q ≤ A x by unfold A; omega)
  constructor
  · change Data (V x) (d x (k x))
    match h : k x with
    | 0 => exact (ev x).1.mono (Nat.le_trans small width)
    | t+1 =>
      let u : Fin (k x) := ⟨t,by omega⟩
      exact (eu ⟨x,u⟩).1.mono (Nat.le_trans (full u) width)
  intro m hm
  obtain ⟨y,r,le,first,save,val⟩ := (ev x).2 m hm
  obtain ⟨u,s,ls,second,keep,span⟩ := (ea x).2 y ((hm.kept save).up 1)
  have ready := save.trans (keep.lower (Nat.le_succ _))
  have bits : b+2 ≤ A x := Nat.le_add_left ..
  have reg : Addr (b+S.h x) (A x) (P.r+2) := reg_room bits (by omega)
  let v := write u (P.r+2) 0
  have init : Eval (b+S.h x) (A x) (.op (.literal (P.r+2) 0)) u v 1 :=
    .op (.literal reg (reg.down (show 0 ≤ P.r+2 by omega)).data)
  have ready' : Keep P.r b m v := ready.trans (Keep.save (by omega) (by omega) _)
  have cell : v P.r = d x 0 :=
    (write_other (show P.r ≠ P.r+2 by omega) u _).trans
      ((keep _ (.inl (Nat.lt_succ_self _))).trans val)
  have cnt : v (P.r+1) = k x :=
    (write_other (show P.r+1 ≠ P.r+2 by omega) u _).trans span
  obtain ⟨t,r',limit,loop,last,out⟩ := fold_run eu x (A x) full (by omega) bits
    ((ea x).1.mono dim) 0 (k x) (Nat.zero_add _) v (hm.kept ready') cell cnt (write_same ..)
  have both := (first.mono (Nat.le_refl _) small).seq
    ((second.mono (Nat.le_refl _) dim).seq (init.seq loop))
  exact ⟨t,_,by unfold V A at *; omega,both.mono (Nat.le_refl _) width,ready'.trans last,out⟩

theorem Read.acc (small : Short (fun a : Cursor k => S.n a.1)
    (fun a => d a.1 a.2.val)) :
    Read (S.fold k d) (fun a => d a.1 a.2.val) :=
  Read.bound_arg _ small

theorem Read.fold_index (count : Reads S k) (d : I → Nat → Int) :
    Reads (S.fold k d) (fun a => a.2.val) :=
  Read.bind (Read.at_index count (fun x _ => S.data x)) _

end MSSC.Edition2
