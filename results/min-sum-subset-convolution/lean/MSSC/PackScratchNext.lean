import MSSC.PackScratch
import MSSC.PackConsume

/-! Transfer between protected registers and temporary arrays.
The intermediate scalar is saved before the next command reuses
the same scratch interval. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I : Type} {S : Scope I} {v w : I → Int} {H T U V : I → Nat}

theorem Scan.scratch (h : Scan S v T) (addr : Reads S S.h) (room : ∀ i, S.h i < H i) :
    Scratch S H v T := by
  refine ⟨h.short,room,?_⟩
  intro J D q ctx
  have lt (i : J) : D.h i < H (q i) := by rw [ctx.same];exact room _
  let ext : Extends D (D.grow (fun i => H (q i))) id :=
    Extends.self (fun i => Nat.le_of_lt (lt i))
  have read := h.grow (ctx.toExtends.trans ext)
  have ptr : Reads (D.grow (fun i => H (q i))) D.h :=
    (addr.grow (ctx.toExtends.trans ext)).congr (fun i => (ctx.same i).symm)
  exact ⟨_,read.store ptr lt,fun i j hj => write_other (show j ≠ D.h i by have := lt i;omega) _ _,
    fun _ => write_same ..⟩

namespace Scratch

variable (h : Scratch S H v T)
include h

theorem enter (addr : Reads S S.h) :
    ∃ mid, Write (S.grow H) mid T ∧
      (∀ i j, j < S.h i ∨ H i ≤ j → mid i j = S.data i j) ∧
      Read ((S.grow H).update mid) v := by
  obtain ⟨mid,cmd,fr,out⟩ := h.run (Borrow.self S)
  let D := (S.grow H).update mid
  let ext : Extends S D id :=
    ⟨id,fun _ _ => rfl,fun _ => rfl,fun i => Nat.le_of_lt (h.room i),
      fun i j hj => fr _ _ (.inl hj)⟩
  have eq : (fun i => D.data i (S.h i)) = v := funext out
  have small : Short D.n (fun i => D.data i (S.h i)) := eq.symm ▸ h.small
  have src : Reads D S.h := addr.grow ext
  exact ⟨mid,cmd,fr,(src.load h.room small).congr out⟩

theorem reprice (small : Poly S.n V) (le : ∀ i, T i ≤ V i*(U i+1)) :
    Scratch S H v U := by
  refine ⟨h.small,h.room,?_⟩
  intro J D q ctx
  obtain ⟨out,cmd,ok⟩ := h.run ctx
  have cap : Poly D.n (fun i => V (q i)) := by
    obtain ⟨d,t⟩ := small
    exact ⟨d,fun i => by rw [ctx.size];exact t _⟩
  exact ⟨out,cmd.reprice cap (fun _ => le _),ok⟩

theorem mono (le : ∀ i, T i ≤ U i) : Scratch S H v U :=
  h.reprice (.const S.n 1) fun i => by rw [Nat.one_mul];exact Nat.le_succ_of_le (le i)

theorem congr (eq : ∀ i, v i = w i) : Scratch S H w T :=
  (funext eq : v=w) ▸ h

theorem next (addr : Reads S S.h) (z : Scratch (S.bind v) H w U) :
    Scratch S H w (fun i => T i + U i) := by
  refine ⟨z.small,h.room,?_⟩
  intro J D q ctx
  have ptr : Reads D D.h := (addr.grow ctx.toExtends).congr (fun i => (ctx.same i).symm)
  obtain ⟨mid,cmd,fr,read⟩ := (h.borrow ctx).enter ptr
  let keep : Borrow D (D.update mid) id :=
    ⟨⟨id,fun _ _ => rfl,fun _ => rfl,fun _ => Nat.le_refl _,
      fun i j hj => fr i j (.inl hj)⟩,fun _ => rfl⟩
  obtain ⟨out,step,frame,eq⟩ := z.run ((ctx.trans keep).bind v)
  have go := cmd.seq (read.scan.continueWith step)
  refine ⟨out,go.mono (fun i => by simp),?_,eq⟩
  intro i j hj
  exact (frame _ _ hj).trans (fr i j hj)

theorem use (addr : Reads S S.h) (z : Read (S.bind v) w) : Scratch S H w T :=
  (h.next addr (z.scan.scratch (addr.bind v) h.room)).mono (fun _ => Nat.le_refl _)

end Scratch
end MSSC.Edition2
