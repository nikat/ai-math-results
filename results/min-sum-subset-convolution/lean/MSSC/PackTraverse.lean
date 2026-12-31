import MSSC.PackFor

/-! Compile a traversal from a read of its length and a single body
program. The loop counter and all width checks are included. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I : Type} {S : Scope I} {k : I → Nat} {d : I → Nat → Mem} {C : I → Nat → Nat}

theorem Write.traverse (count : Reads S k) (start : ∀ x, d x 0 = S.data x)
    (step : Write (S.within k d) (fun a => d a.1 (a.2.val+1)) (fun a => C a.1 a.2.val)) :
    Write S (fun x => d x (k x)) (fun x => charges (C x) 0 (k x)) := by
  intro P
  obtain ⟨i,hi,run⟩ := count P
  obtain ⟨j,hj,next⟩ := step (P.inner k d)
  change P.r+2 < j at hj
  refine ⟨max i j,by omega,?_⟩
  intro b hb
  obtain ⟨c,F,hF,ev⟩ := run b (by omega)
  obtain ⟨body,G,hG,eu⟩ := next b (by omega)
  obtain ⟨q,hq⟩ := hG
  let A := fun x => F x+(S.n x+2)^q+(b+2)
  have a : Poly S.n A :=
    (hF.add (show Poly S.n (fun x => (S.n x+2)^q) from ⟨q,fun _ => Nat.le_refl _⟩)).add
      (Poly.const _ _)
  refine ⟨.seq c (.seq (.op (.literal (P.r+1) 0)) (forCmd P.r body)),
    fun x => A x+6, a.add (Poly.const _ _),?_⟩
  intro x m hm
  obtain ⟨u,l,le,first,keep,val⟩ := (ev x).2 m hm
  have small : F x ≤ A x := by unfold A; omega
  have full (j : Fin (k x)) : G ⟨x,j⟩ ≤ A x :=
    Nat.le_trans (hq ⟨x,j⟩) (show (S.n x+2)^q ≤ A x by unfold A; omega)
  have width : b+2 ≤ A x := Nat.le_add_left ..
  have reg : Addr (b+S.h x) (A x) (P.r+1) := reg_room width (by omega)
  let v := write u (P.r+1) 0
  have init : Eval (b+S.h x) (A x) (.op (.literal (P.r+1) 0)) u v 1 :=
    .op (.literal reg (reg.down (show 0 ≤ P.r+1 by omega)).data)
  have ready : Keep P.r b m v := keep.trans (Keep.save (Nat.le_succ _) (by omega) _)
  have cell : v P.r = k x := by rw [show v P.r = u P.r by simp [v,write]]; exact val
  obtain ⟨t,r,limit,loop,last⟩ := for_run eu x (A x) full (by omega) width
    ((ev x).1.mono small) 0 (k x) (Nat.zero_add _) v (hm.kept ready).regs
    (by rw [start]; exact (hm.kept ready).heap) cell (write_same ..)
  have both := (first.mono (Nat.le_refl _) small).seq (init.seq loop)
  refine ⟨t,l+(1+r),?_,both.mono (Nat.le_refl _) (Nat.le_add_right ..),
    fun i hi => (last.regs i hi).trans (ready _ (.inl hi)),last.heap⟩
  dsimp only
  rw [Nat.mul_succ]
  omega

theorem Read.at_index (count : Reads S k) (d : I → Nat → Mem) :
    Reads (S.within k d) (fun a => a.2.val) := by
  apply Read.bound_arg
  have h : Poly S.n (fun x => word (k x)) := count.short
  exact (h.pre (fun a : Cursor k => a.1)).le fun a =>
    Data.smaller (Nat.le_refl _) (Nat.le_of_lt a.2.isLt)

theorem charges_fixed (m i k : Nat) : charges (fun _ => m) i k = (m+1)*k := by
  induction k generalizing i with
  | zero => simp [charges]
  | succ k ih => rw [charges,ih,Nat.mul_succ,Nat.add_comm]

theorem Write.repeatFixed {T : I → Nat} (count : Reads S k) (start : ∀ x, d x 0 = S.data x)
    (step : Write (S.within k d) (fun a => d a.1 (a.2.val+1)) (fun a => T a.1)) :
    Write S (fun x => d x (k x)) (fun x => (T x+1)*k x) := by
  apply (Write.traverse (C:=fun x _ => T x) count start step).mono
  intro x
  exact Nat.le_of_eq (charges_fixed ..)

end MSSC.Edition2
