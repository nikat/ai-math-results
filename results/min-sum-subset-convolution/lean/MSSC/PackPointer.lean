import MSSC.PackExpr

/-! Indirect reads. The logical index is evaluated first and the
constant offset is added by the generated program. The high-water
mark is the physical end of the logical array. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I : Type} {S : Scope I} {k : I → Nat}

theorem Reads.pointer (h : Reads S k) (P : Ports S) :
    ∃ R, P.r < R ∧ ∀ b, R ≤ b →
    ∃ (c : Cmd) (W : I → Nat), Poly S.n W ∧
      Computes P b (fun x => ↑(b+k x : Nat)) c W := by
  obtain ⟨R,hR,ev⟩ := h P
  refine ⟨R+1,by omega,?_⟩
  intro b hb
  obtain ⟨c,F,small,run⟩ := ev b (by omega)
  refine ⟨.seq c (.seq (.op (.literal (P.r+1) b)) (.op (.add P.r (P.r+1) P.r))),
    fun x => F x+(b+5),small.add (Poly.const _ _),?_⟩
  intro x
  let W := F x+(b+5)
  have wb : Data (b+2) b := by
    change b.log2+2 ≤ b+2
    exact Nat.add_le_add_right (Nat.log2_le_self b) 2
  have fit : Data W (↑(b+k x : Nat)) := by
    rw [Int.natCast_add]
    exact (binary_data .add wb (run x).1).mono (by unfold W; omega)
  refine ⟨fit,?_⟩
  intro m hm
  obtain ⟨u,l,le,work,keep,idx⟩ := (run x).2 m hm
  have slot : Addr (b+S.h x) W (P.r+1) := reg_room (by unfold W; omega) (by omega)
  have dst := slot.down (Nat.le_succ _)
  let t := write u (P.r+1) (↑b)
  have val : Bin.add.apply (t (P.r+1)) (t P.r) = (↑(b+k x : Nat)) := by
    simp [t,Bin.apply,write_other (Nat.ne_of_lt (Nat.lt_succ_self P.r)),idx]
  have ok : Data W (Bin.add.apply (t (P.r+1)) (t P.r)) := by rw [val]; exact fit
  have use : Eval (b+S.h x) W (.op (.literal (P.r+1) b)) u t 1 :=
    .op (.literal slot (wb.mono (by unfold W; omega)))
  refine ⟨_,l+(1+1),by dsimp; omega,
      (work.mono (Nat.le_refl _) (show F x ≤ W by unfold W; omega)).seq
      (use.seq (.op (.binary .add dst slot dst ok))),?_,(write_same ..).trans val⟩
  exact (keep.trans (Keep.save (Nat.le_succ _) (by omega) _)).trans
    (Keep.save (Nat.le_refl _) (by omega) _)

theorem Reads.load (h : Reads S k) (inside : ∀ x, k x < S.h x)
    (size : Short S.n (fun x => S.data x (k x))) :
    Read S (fun x => S.data x (k x)) := by
  intro P
  obtain ⟨R,hR,ev⟩ := h.pointer P
  refine ⟨R,hR,?_⟩
  intro b hb
  obtain ⟨c,F,small,run⟩ := ev b hb
  let G := fun x => word (S.data x (k x))
  refine ⟨.seq c (.op (.load P.r P.r)),fun x => F x+G x+(b+2),
    (small.add size).add (Poly.const _ _),?_⟩
  intro x
  let W := F x+G x+(b+2)
  have fit : Data W (S.data x (k x)) := by change G x ≤ W; unfold W; omega
  refine ⟨fit,?_⟩
  intro m hm
  obtain ⟨u,l,le,work,keep,idx⟩ := (run x).2 m hm
  have dst : Addr (b+S.h x) W P.r := reg_room (by unfold W; omega) (by omega)
  have ptr : Addr (b+S.h x) W (u P.r).toNat := by
    rw [idx,Int.toNat_natCast]
    exact ⟨by have := inside x; omega,(run x).1.mono (by unfold W; omega)⟩
  have val : u (u P.r).toNat = S.data x (k x) := by
    rw [idx,Int.toNat_natCast]; exact (hm.kept keep).heap _
  have ok : Data W (u (u P.r).toNat) := by rw [val]; exact fit
  exact ⟨_,l+1,by dsimp; omega,
    (work.mono (Nat.le_refl _) (show F x ≤ W by unfold W; omega)).seq
      (.op (.load dst dst ptr ok)),keep.trans (Keep.save (Nat.le_refl _) (by omega) _),
    (write_same ..).trans val⟩

end MSSC.Edition2
