import MSSC.PackBucketRead

/-! Composition with a private dictionary. It can occupy any
initial part of the scratch interval used by an increment. -/
namespace MSSC.Edition2
open Dense.Contraction RAM RAM.Flow

variable {I : Type} {S : Scope I} {dest L H top T U : I → Nat} {f : I → Nat → Int}

theorem Borrow.restore {out : I → Mem}
    (frame : ∀ i j, j < S.h i ∨ top i ≤ j → out i j = S.data i j) :
    Nonempty (Borrow S (S.update out) id) :=
  ⟨⟨⟨id,fun _ _ => rfl,fun _ => rfl,fun _ => Nat.le_refl _,
     fun i j hj => frame i j (.inl hj)⟩,fun _ => rfl⟩⟩

theorem Increment.prepared {out : I → Mem} (area : Dense.Contraction.Array S dest L H)
    (addr : Reads S top) (small : ∀ i, S.h i ≤ top i) (le : ∀ i, top i ≤ dest i)
    (frame : ∀ i j, j < S.h i ∨ top i ≤ j → out i j = S.data i j) :
    Dense.Contraction.Array ((S.grow top).update out) dest L H := by
  let D := (S.grow top).update out
  let ext : Extends S D id :=
    ⟨id,fun _ _ => rfl,fun _ => rfl,small,fun i j hj => frame _ _ (.inl hj)⟩
  refine ⟨addr.grow ext,area.output.grow ext,area.len.grow ext,area.room,
    fun i => Nat.le_trans (area.reg i) (small i),fun i j hj =>
      (frame _ _ (.inl (Nat.lt_of_lt_of_le hj (area.reg i)))).trans (area.init i j hj),?_⟩
  obtain ⟨w,p,bound⟩ := area.bound
  refine ⟨w,p,?_⟩
  intro i j hj
  change (out i (dest i+j)).natAbs ≤ _
  rw [frame i _ (.inr (Nat.le_trans (le i) (Nat.le_add_right ..)))]
  exact bound _ _ hj

theorem Increment.prepare (addr : Reads S top) (small : ∀ i, S.h i ≤ top i)
    (le : ∀ i, top i ≤ dest i)
    (make : ∀ {J : Type} {D : Scope J} {q : J → I}, Borrow S D q →
      ∃ mid, Write (D.grow (fun i => top (q i))) mid (fun i => T (q i)) ∧
        (∀ i j, j < D.h i ∨ top (q i) ≤ j → mid i j = D.data i j) ∧
        Increment ((D.grow (fun i => top (q i))).update mid)
          (fun i => dest (q i)) (fun i => L (q i)) (fun i => U (q i)) (fun i => f (q i))) :
    Increment S dest L (fun i => T i+U i) f := by
  constructor
  · obtain ⟨_,_,_,next⟩ := make (Borrow.self S)
    exact next.width
  intro J D q ctx cap area
  obtain ⟨mid,init,fr,next⟩ := make ctx
  have low (i : J) : D.h i ≤ top (q i) := by rw [ctx.same];exact small _
  have space := prepared area (addr.grow ctx.toExtends) low (fun _ => le _) fr
  obtain ⟨out,cmd,eff⟩ := next.write space
  have high (i : J) : top (q i) ≤ cap i :=
    Nat.le_trans (le _) (Nat.le_trans (Nat.le_add_right ..) (area.room i))
  refine ⟨out,(init.grow high).seq cmd,?_,?_⟩
  · intro i j hj
    exact (eff.1 i j hj).trans (congrArg (·+f (q i) j)
      (fr _ _ (.inr (Nat.le_trans (le _) (Nat.le_add_right ..)))))
  · intro i j hj
    rcases hj with l|r
    · exact (eff.2 i j (.inl (Nat.lt_of_lt_of_le l (low i)))).trans (fr _ _ (.inl l))
    · exact (eff.2 i j (.inr r)).trans
        (fr _ _ (.inr (Nat.le_trans (le _) (Nat.le_trans (Nat.le_add_right ..) r))))

end MSSC.Edition2
