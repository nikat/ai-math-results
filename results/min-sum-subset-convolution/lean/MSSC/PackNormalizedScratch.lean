import MSSC.PackNormalizedScore
import MSSC.PackIncrementSingle

/-! Form a corrected table in scratch space, scan it once and keep
only the normalized score. The output slot may coincide with a table
entry since the scan finishes before the final store. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I : Type} {S : Scope I} {dest T H L : I → Nat}

theorem Increment.scratch_scan {f : I → Nat → Int} {v : I → Int}
    (base : Reads S S.h) (addr : Reads S dest) (cnt : Reads S L)
    (reg : ∀ i, 80 ≤ S.h i) (zero : ∀ i j, j < 80 → S.data i j = 0)
    (low : ∀ i, S.h i ≤ dest i) (room : ∀ i, dest i + L i ≤ H i)
    (space : ∀ i, S.h i < H i)
    (act : Increment S dest L T f)
    (scan : ∀ {J : Type} {D : Scope J} {q : J → I}, Extends S D q →
      Read (D.pick (fun i => L (q i))) (fun a => f (q a.1) a.2.val) →
      Scan D (fun i => v (q i)) (fun i => L (q i))) :
    Scratch S H v (fun i => L i + T i) := by
  have run {J : Type} {D : Scope J} {q : J → I} (ctx : Borrow S D q) :
      Short D.n (fun i => v (q i)) ∧
      ∃ out, Write (D.grow (fun i => H (q i))) out (fun i => L (q i)+T (q i)) ∧
        (∀ i j, j < D.h i ∨ H (q i) ≤ j → out i j = D.data i j) ∧
        (∀ i, out i (D.h i) = v (q i)) := by
    have start : Reads D D.h := (base.grow ctx.toExtends).congr fun i => (ctx.same i).symm
    have safe (i : J) : 80 ≤ D.h i := by rw [ctx.same]; exact reg _
    have empty (i : J) (j : Nat) (hj : j < 80) : D.data i j = 0 :=
      (ctx.data i j (Nat.lt_of_lt_of_le hj (reg _))).trans (zero _ _ hj)
    have le (i : J) : D.h i ≤ dest (q i) := by rw [ctx.same]; exact low _
    obtain ⟨out,cmd,frame,_,read⟩ := Increment.collect (H:=fun i => H (q i)) start
      (addr.grow ctx.toExtends) (cnt.grow ctx.toExtends) safe empty le
      (fun _ => room _) (act.borrow ctx)
    let F := (D.grow (fun i => H (q i))).update out
    have lt (i : J) : D.h i < H (q i) := by rw [ctx.same]; exact space _
    have ext : Extends D F id :=
      ⟨id,fun _ _ => rfl,fun _ => rfl,fun i => Nat.le_of_lt (lt i),
        fun i j hj => frame _ _ (.inl hj)⟩
    have loop := scan (ctx.toExtends.trans ext) read
    have back := loop.store (start.grow ext) lt
    refine ⟨loop.short,_,(cmd.seq back).reprice (Poly.const _ 2) (fun _ => by simp only [id]; omega),?_,
      fun _ => write_same ..⟩
    intro i j hj
    have := lt i
    have := room (q i)
    exact (write_other (show j ≠ D.h i by omega) _ _).trans (frame _ _ (by omega))
  exact ⟨(run (Borrow.self S)).1,space,fun ctx => (run ctx).2⟩

namespace Dense.Trial
open Block

variable {m d r : Nat} {p : Sheet m d r} {v : I → Pattern p} {t : I → Trial}
    {live : ∀ i, (v i).Place → Bool}

theorem scratch_score (h : Pattern.Input S v) (quota : Reads S (fun i => (v i).z.j))
    (cnt : Reads S (fun i => (v i).cellCount))
    (on : Read (S.pick (fun i => (v i).cellCount)) (fun a => if live a.1 a.2 then 1 else 0))
    (one : ∀ i c, live i c = true → ∀ u, (t i).mass (v i) c u = 1)
    (base : Reads S S.h) (addr : Reads S dest)
    (reg : ∀ i, 80 ≤ S.h i) (zero : ∀ i j, j < 80 → S.data i j = 0)
    (low : ∀ i, S.h i ≤ dest i) (room : ∀ i, dest i+(v i).cellCount ≤ H i)
    (space : ∀ i, S.h i < H i)
    (act : Increment S dest (fun i => (v i).cellCount) T
      (fun i => (t i).corrected (v i) .cell .z)) :
    Scratch S H (fun i => priceOf (v i) (t i) (live i)) (fun i => (v i).cellCount+T i) := by
  apply Increment.scratch_scan base addr cnt reg zero low room space act
  intro J D q ctx read
  have count := cnt.grow ctx
  have flags := on.useCursor (j:=fun a => a.2)
    (ctx.trans (View.pick D (fun i => (v (q i)).cellCount)).extendsTo) count.index
  exact read_score (t:=fun i => t (q i)) (live:=fun i => live (q i))
    (h.grow ctx) (quota.grow ctx) count flags (fun i => one (q i)) read

end Dense.Trial
end MSSC.Edition2
