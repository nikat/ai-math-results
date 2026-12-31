import MSSC.PackTraverse

/-! Branch conditions can narrow the input domain of each arm.
An arm only needs bounds on the data for which it is reached. -/
namespace MSSC.Edition2
open RAM RAM.Flow
variable {I : Type} {S : Scope I} {z v : I → Int}

def Scope.whereTrue (S : Scope I) (p : I → Prop) : Scope {x // p x} :=
  S.pre Subtype.val

theorem Read.test (cond : Read S z)
    (yes : Read (S.whereTrue (fun x => 0 < z x)) (fun x => v x.val))
    (no : Read (S.whereTrue (fun x => z x ≤ 0)) (fun x => v x.val)) :
    Read S v := by
  intro P
  obtain ⟨i,hi,run⟩ := cond P
  obtain ⟨j,_,pos⟩ := yes ⟨P.get,P.r,P.low⟩
  obtain ⟨k,_,neg⟩ := no ⟨P.get,P.r,P.low⟩
  refine ⟨max (max i j) k+1,by omega,?_⟩
  intro b hb
  obtain ⟨c,F,hF,ev⟩ := run b (by omega)
  obtain ⟨u,G,⟨g,hG⟩,eu⟩ := pos b (by omega)
  obtain ⟨t,H,⟨h,hH⟩,et⟩ := neg b (by omega)
  let W := fun x => F x+(S.n x+2)^g+(S.n x+2)^h+(b+4)
  have sm : Poly S.n W :=
    ((hF.add (show Poly S.n (fun x => (S.n x+2)^g) from ⟨g,fun _ => Nat.le_refl _⟩)).add
      (show Poly S.n (fun x => (S.n x+2)^h) from ⟨h,fun _ => Nat.le_refl _⟩)).add
      (Poly.const _ _)
  refine ⟨.seq c (.branch P.r (P.r+1) (.seq u (.op (.literal (P.r+1) 0))) t),W,sm,?_⟩
  intro x
  have slot : Addr (b+S.h x) (W x) (P.r+1) := reg_room (by unfold W; omega) (by omega)
  have reg := slot.down (Nat.le_succ _)
  have small : F x ≤ W x := by unfold W; omega
  by_cases good : 0 < z x
  · let a : {x // 0 < z x} := ⟨x,good⟩
    have width : G a ≤ (S.n x+2)^g := hG a
    have room : G a ≤ W x := by unfold W; omega
    refine ⟨(eu a).1.mono room,?_⟩
    intro m hm
    obtain ⟨s,l,le,first,keep,val⟩ := (ev x).2 m hm
    have tmp := hm.kept keep
    obtain ⟨p,r,fr,work,save,res⟩ := (eu a).2 s ⟨tmp.regs,tmp.heap⟩
    have reset : Eval (b+S.h x) (W x) (.op (.literal (P.r+1) 0)) p (write p (P.r+1) 0) 1 :=
      .op (.literal slot (reg.down (show 0 ≤ P.r by omega)).data)
    refine ⟨_,l+(1+(r+1)+1),by unfold W; omega,(first.mono (Nat.le_refl _) small).seq
      (.thenPos reg (by omega) ((work.mono (Nat.le_refl _) room).seq reset)
      slot (by simp)),(keep.trans save).trans (Keep.save (Nat.le_succ _) (by omega) _),?_⟩
    exact (write_other (Nat.ne_of_lt (Nat.lt_succ_self _)) _ _).trans res
  · let a : {x // z x ≤ 0} := ⟨x,by omega⟩
    have width : H a ≤ (S.n x+2)^h := hH a
    have room : H a ≤ W x := by unfold W; omega
    refine ⟨(et a).1.mono room,?_⟩
    intro m hm
    obtain ⟨s,l,le,first,keep,val⟩ := (ev x).2 m hm
    have tmp := hm.kept keep
    obtain ⟨p,r,fr,work,save,res⟩ := (et a).2 s ⟨tmp.regs,tmp.heap⟩
    exact ⟨_,l+(1+r),by unfold W; omega,(first.mono (Nat.le_refl _) small).seq
      (.elseNonpos reg (by omega) (work.mono (Nat.le_refl _) room)),keep.trans save,res⟩

theorem Read.ifPos {w : I → Int} (cond : Read S z) (yes : Read S v) (no : Read S w) :
    Read S (fun x => if 0 < z x then v x else w x) := by
  apply cond.test
  · exact (yes.pre Subtype.val).congr fun x => (ite_eq_left x.property).symm
  · exact (no.pre Subtype.val).congr fun x => (ite_eq_right (Int.not_lt.mpr x.property)).symm

theorem Read.toNat (a : Read S v) : Reads S (fun x => (v x).toNat) :=
  (a.ifPos a (Read.literal _ 0)).congr fun x => by dsimp; split <;> omega

theorem Reads.sub {v w : I → Nat} (a : Reads S v) (b : Reads S w) :
    Reads S (fun x => v x-w x) :=
  (Read.sub a b).toNat.congr fun x => by omega

end MSSC.Edition2
