import MSSC.PackIncrementSingle

/-! Consume a scalar workspace result, release its arena, and
accumulate a vector while retaining the scalar in a register. -/
namespace MSSC.Edition2
open RAM RAM.Flow Dense.Contraction

variable {I : Type} {S : Scope I} {dest L T U H V : I → Nat}
    {f : I → Nat → Int} {z : I → Int}

theorem Increment.reprice (h : Increment S dest L T f)
    (p : Poly S.n V) (le : ∀ i, T i ≤ V i*(U i+1)) :
    Increment S dest L U f := by
  refine ⟨h.width,?_⟩
  intro J D q ctx cap area
  obtain ⟨out,cmd,eff⟩ := h.run ctx area
  have poly := p.grow ctx.toExtends
  exact ⟨out,cmd.reprice poly (fun i => le (q i)),eff⟩

theorem Scratch.increment (s : Scratch S H z T) (addr : Reads S S.h)
    (high : ∀ i, H i ≤ dest i) (step : Increment (S.bind z) dest L U f) :
    Increment S dest L (fun i => T i + U i) f := by
  refine ⟨step.width,?_⟩
  intro J D q ctx cap area
  have base : Reads D D.h := (addr.grow ctx.toExtends).congr fun i => (ctx.same i).symm
  obtain ⟨mid,cmd,fr,pick⟩ := (s.borrow ctx).enter base
  obtain ⟨keep⟩ := Borrow.restore fr
  let F := (D.update mid).bind (fun i => z (q i))
  have ref : Borrow D F id := keep.trans (View.bind _ _).borrow
  have next : Dense.Contraction.Array F (fun i => dest (q i)) (fun i => L (q i)) cap := by
    refine ⟨area.start.grow ref.toExtends,area.output.grow ref.toExtends,area.len.grow ref.toExtends,
      area.room,area.reg,fun i j hj =>
        (ref.data _ _ (Nat.lt_of_lt_of_le hj (area.reg i))).trans (area.init i j hj),?_⟩
    obtain ⟨b,B,old⟩ := area.bound
    refine ⟨b,B,?_⟩
    intro i j hj
    change (mid i (dest (q i)+j)).natAbs ≤ _
    rw [fr i _ (.inr (Nat.le_trans (high _) (Nat.le_add_right ..)))]
    exact old _ _ hj
  obtain ⟨out,add,ok,held⟩ := step.run ((ctx.trans keep).bind z) next
  have limit (i : J) : H (q i) ≤ cap i :=
    Nat.le_trans (high _) (Nat.le_trans (Nat.le_add_right ..) (area.room i))
  have load := pick.grow (Extends.self (S:=(D.grow (fun i => H (q i))).update mid) limit)
  exact ⟨out,cmd.grow limit |>.seq ((load.scan.continueWith add).mono (fun _ => by simp)),
    fun i j hj => (ok i j hj).trans (congrArg (·+f (q i) j)
      (fr i _ (.inr (Nat.le_trans (high _) (Nat.le_add_right ..))))),
    fun i j hj => (held i j hj).trans (fr i j (hj.imp_right fun h =>
      Nat.le_trans (high _) (Nat.le_trans (Nat.le_add_right ..) h)))⟩

end MSSC.Edition2
