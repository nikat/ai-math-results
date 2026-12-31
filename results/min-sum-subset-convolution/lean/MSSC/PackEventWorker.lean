import MSSC.PackEventAccess

/-! Both loops in the tag computation call a single counting
program. The temporary lists are discarded after each call. -/
namespace MSSC.Edition2.Dense.Trial
open Block Contraction FloorFilter FloorFilter.Packed

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {v : I → Pattern p} {t : I → Trial} {dest H : I → Nat} {w : Binary.Zone}

theorem Counter.worker (h : Input S (fun i => (v i).n) (fun i => (v i).cellCount) t)
    (format : p.Format) (sound : ∀ i, (v i).Sound)
    (base : Reads S S.h) (addr : Reads S dest)
    (reg : ∀ i, 80 ≤ S.h i) (zero : ∀ i j, j < 80 → S.data i j = 0)
    (low : ∀ i, S.h i + (v i).scanSpace ≤ dest i) (room : ∀ i, dest i < H i)
    (counter : Counter S v w t) :
    Tags.Reuse.Worker S (fun i => bits (t i).cs) (fun i => (v i).n) H
      (fun i => (v i).scanCost w (t i).cs.length)
      (fun i => (t i).events (v i)) (fun i => offsets (t i).cs) := by
  intro J D q ctx b z pos _ code _ U E r ext j a step lt val _
  let ref := ctx.trans ext
  let idx := fun i => q (r i)
  have start : Reads E E.h := (base.view ref).congr fun i => (ref.high i).symm
  have dst := addr.view ref
  have large (i : U) : 80 ≤ E.h i := by rw [ref.high];exact reg _
  have empty (i : U) (k : Nat) (hk : k < 80) : E.data i k = 0 := by
    rw [ref.data]
    exact zero _ _ hk
  have le (i : U) : E.h i + (v (idx i)).scanSpace ≤ dest (idx i) := by
    rw [ref.high]
    exact low _
  have data := h.grow ref.extendsTo
  have precision := step.add (Reads.const E 1)
  have cap : Poly E.n (fun i => j i + 1) := data.cs.short.le lt
  have withTag := data.candidate (code.view ext) (pos.view ext) val
  have act := counter ref withTag (fun _ => rfl) precision cap (pos.view ext) dst le
  have job := Increment.single (H:=fun i => H (idx i)) start dst large empty
    (fun i => Nat.le_trans (Nat.le_add_right ..) (le i)) (fun i => room (idx i)) act
  exact job.congr fun i => sweep_score (v (idx i)) (t (idx i)) format (sound _) (b (r i))
    (Tags.unpack (bits (t (idx i)).cs) (z (r i))) (j i+1) (a i)

end MSSC.Edition2.Dense.Trial
