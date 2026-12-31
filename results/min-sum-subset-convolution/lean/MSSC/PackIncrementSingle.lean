import MSSC.PackRefundScope

/-! Return the result of a one-cell increment to the compiler's
scalar scratch interface, retaining all cells outside the arena. -/
namespace MSSC.Edition2.Increment
open RAM RAM.Flow

variable {I : Type} {S : Scope I} {dest T H : I → Nat} {f : I → Nat → Int}

theorem single (base : Reads S S.h) (addr : Reads S dest)
    (reg : ∀ i, 80 ≤ S.h i) (zero : ∀ i j, j < 80 → S.data i j = 0)
    (low : ∀ i, S.h i ≤ dest i) (room : ∀ i, dest i < H i)
    (act : Increment S dest (fun _ => 1) T f) :
    Scratch S H (fun i => f i 0) T := by
  have space (i : I) : S.h i < H i := Nat.lt_of_le_of_lt (low i) (room i)
  refine ⟨?_,space,?_⟩
  · obtain ⟨b,p,q⟩ := act.width
    exact short_of_power p (fun i => q i 0)
  intro J D q ctx
  have start : Reads D D.h := (base.grow ctx.toExtends).congr fun i => (ctx.same i).symm
  have safe (i : J) : 80 ≤ D.h i := by rw [ctx.same];exact reg _
  have empty (i : J) (j : Nat) (hj : j < 80) : D.data i j = 0 :=
    (ctx.data i j (Nat.lt_of_lt_of_le hj (reg _))).trans (zero _ _ hj)
  have le (i : J) : D.h i ≤ dest (q i) := by rw [ctx.same];exact low _
  obtain ⟨out,cmd,frame,_,read⟩ := collect (H:=fun i => H (q i)) start (addr.grow ctx.toExtends)
    (Reads.const D 1) safe empty le (fun _ => room _) (act.borrow ctx)
  let F := (D.grow (fun i => H (q i))).update out
  have lt (i : J) : D.h i < H (q i) := Nat.lt_of_le_of_lt (le i) (room _)
  have ext : Extends D F id :=
    ⟨id,fun _ _ => rfl,fun _ => rfl,fun i => Nat.le_of_lt (lt i),
      fun i j hj => frame _ _ (.inl hj)⟩
  have val : Read F (fun i => f (q i) 0) :=
    read.useCursor (k:=fun _ : J => 1) (q:=id) (j:=fun _ => (⟨0,Nat.zero_lt_one⟩ : Fin 1))
      (Borrow.self F).toExtends (Reads.const F 0)
  have back := (start.grow ext).store lt val
  refine ⟨_,(cmd.seq back).reprice (Poly.const _ 1) (fun _ => by omega),?_,fun _ => write_same ..⟩
  intro i j hj
  have := lt i
  have := room (q i)
  exact (write_other (show j ≠ D.h i by omega) _ _).trans (frame _ _ (by omega))

end MSSC.Edition2.Increment
