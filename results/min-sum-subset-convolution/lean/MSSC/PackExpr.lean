import MSSC.PackScope

/-! Composition of integer expressions on the signed machine. Each
operation extends the same program and adds one temporary register at
most. The cost estimate includes evaluation of both operands. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I : Type} {S : Scope I}

theorem Read.binary {v w : I → Int} (a : Read S v) (op : Bin) (d : Read S w) :
    Read S (fun x => op.apply (v x) (w x)) := by
  intro P
  obtain ⟨i,hi,run⟩ := a P
  obtain ⟨j,hj,next⟩ := d (P.up 1)
  change P.r+1 < j at hj
  refine ⟨max i j,by omega,?_⟩
  intro b hb
  obtain ⟨c,F,hF,ev⟩ := run b (by omega)
  obtain ⟨e,G,hG,eu⟩ := next b (by omega)
  refine ⟨.seq c (.seq e (.op (op.op P.r P.r (P.r+1)))),
    fun x => F x+G x+(b+3),(hF.add hG).add (Poly.const _ _),?_⟩
  intro x
  let W := F x+G x+(b+3)
  have fit : Data W (op.apply (v x) (w x)) :=
    (binary_data op (ev x).1 (eu x).1).mono (by unfold W; omega)
  refine ⟨fit,?_⟩
  intro m hm
  obtain ⟨u,l,le,a1,h1,r1⟩ := (ev x).2 m hm
  obtain ⟨t,k,ke,a2,h2,r2⟩ := (eu x).2 u ((hm.kept h1).up 1)
  have v1 : t P.r = v x := (h2 P.r (.inl (Nat.lt_succ_self _))).trans r1
  have slot : Addr (b+S.h x) W (P.r+1) := reg_room (by unfold W; omega) (by omega)
  have dst := slot.down (Nat.le_succ _)
  have ok : Data W (op.apply (t P.r) (t (P.r+1))) := by
    change t (P.r+1) = w x at r2
    rw [v1,r2]; exact fit
  refine ⟨_,l+(k+1),by dsimp; omega,
    (a1.mono (Nat.le_refl _) (show F x ≤ W by unfold W; omega)).seq
      ((a2.mono (Nat.le_refl _) (show G x ≤ W by unfold W; omega)).seq
      (.op (.binary op dst dst slot ok))),?_,?_⟩
  · exact (h1.trans (h2.lower (Nat.le_succ _))).trans (Keep.save (Nat.le_refl _) (by omega) _)
  · rw [write_same,v1]
    change t (P.r+1) = w x at r2
    rw [r2]

theorem Read.add {v w : I → Int} (a : Read S v) (d : Read S w) :
    Read S (fun x => v x+w x) := a.binary .add d

theorem Read.sub {v w : I → Int} (a : Read S v) (d : Read S w) :
    Read S (fun x => v x-w x) := a.binary .sub d

theorem Read.mul {v w : I → Int} (a : Read S v) (d : Read S w) :
    Read S (fun x => v x*w x) := a.binary .mul d

theorem Read.div {v w : I → Int} (a : Read S v) (d : Read S w) :
    Read S (fun x => v x/w x) := a.binary .div d

theorem Read.mod {v w : I → Int} (a : Read S v) (d : Read S w) :
    Read S (fun x => v x%w x) :=
  (a.sub (d.mul (a.div d))).congr fun x => by have := Int.emod_add_mul_ediv (v x) (w x); omega

theorem Reads.const (S : Scope I) (k : Nat) : Reads S (fun _ => k) :=
  Read.literal _ _

theorem Reads.add {v w : I → Nat} (a : Reads S v) (d : Reads S w) :
    Reads S (fun x => v x+w x) :=
  (Read.add a d).congr (fun _ => (Int.natCast_add ..).symm)

theorem Reads.mul {v w : I → Nat} (a : Reads S v) (d : Reads S w) :
    Reads S (fun x => v x*w x) :=
  (Read.mul a d).congr (fun _ => (Int.natCast_mul ..).symm)

theorem Reads.div {v w : I → Nat} (a : Reads S v) (d : Reads S w) :
    Reads S (fun x => v x/w x) :=
  (Read.div a d).congr (fun _ => (Int.natCast_ediv ..).symm)

theorem Reads.mod {v w : I → Nat} (a : Reads S v) (d : Reads S w) :
    Reads S (fun x => v x%w x) :=
  (Read.mod a d).congr (fun _ => (Int.natCast_emod ..).symm)

end MSSC.Edition2
