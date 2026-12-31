import MSSC.PackRectangleRun

/-! Zero the destination, apply a signed increment, and retain
indexed read access throughout a continuation. -/
namespace MSSC.Edition2.Increment
open RAM RAM.Flow Dense.Contraction

variable {I : Type} {S : Scope I} {dest L T H : I → Nat} {f : I → Nat → Int}

theorem collect (base : Reads S S.h) (addr : Reads S dest) (cnt : Reads S L)
    (reg : ∀ i, 80 ≤ S.h i) (zero : ∀ i j, j < 80 → S.data i j = 0)
    (low : ∀ i, S.h i ≤ dest i) (room : ∀ i, dest i+L i ≤ H i)
    (act : Increment S dest L T f) :
    ∃ out, Write (S.grow H) out (fun i => L i+T i) ∧
      (∀ i j, j < S.h i ∨ dest i+L i ≤ j → out i j = S.data i j) ∧
      (∀ i j, j < L i → out i (dest i+j) = f i j) ∧
      Read (((S.grow H).update out).pick L) (fun i => f i.1 i.2.val) := by
  let blank := fun i => region (S.data i) (dest i) (L i) (fun _ => 0)
  have high (i : I) : S.h i ≤ H i :=
    Nat.le_trans (low i) (Nat.le_trans (Nat.le_add_right ..) (room i))
  have prep : Write (S.grow H) blank L := Write.generate (f:=fun _ _ => 0)
    (Extends.self high) addr cnt low room (Read.literal _ _)
  have saved (i : I) (j : Nat) (hj : j < S.h i ∨ dest i+L i ≤ j) :
      blank i j = S.data i j := by
    have := low i
    exact ite_eq_right (by omega)
  let ctx : Borrow S (S.update blank) id :=
    ⟨⟨id,fun _ _ => rfl,fun _ => rfl,fun _ => Nat.le_refl _,
      fun i j hj => saved i j (.inl hj)⟩,fun _ => rfl⟩
  have clear (i : I) (j : Nat) (hj : j < L i) : blank i (dest i+j) = 0 := region_at _ _ _ hj
  have area : Dense.Contraction.Array (S.update blank) dest L H :=
    ⟨base.grow ctx.toExtends,addr.grow ctx.toExtends,cnt.grow ctx.toExtends,room,reg,
      fun i j hj => (saved i j (.inl (Nat.lt_of_lt_of_le hj (reg i)))).trans (zero i j hj),
      ⟨_,Poly.const _ 0,fun i j hj => by change (blank i _).natAbs ≤ _; rw [clear i j hj];decide⟩⟩
  obtain ⟨out,cmd,eff,keep⟩ := act.run ctx area
  have held (i : I) (j : Nat) (hj : j < S.h i ∨ dest i+L i ≤ j) :
      out i j = S.data i j := (keep i j hj).trans (saved i j hj)
  have eq (i : I) (j : Nat) (hj : j < L i) : out i (dest i+j) = f i j := by
    have h : out i (dest i+j) = blank i (dest i+j) + f i j := eff i j hj
    rwa [clear i j hj,Int.zero_add] at h
  refine ⟨out,prep.seq cmd,held,eq,?_⟩
  let D := (S.grow H).update out
  have ext : Extends S D id := ⟨id,fun _ _ => rfl,fun _ => rfl,high,
    fun i j hj => held i j (.inl hj)⟩
  have ptr := ((addr.grow ext).view (View.pick D L)).add (cnt.grow ext).index
  have inRange (i : Cursor L) : dest i.1+i.2.val < (D.pick L).h i :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2.isLt _) (room i.1)
  have a (i : Cursor L) : (D.pick L).data i (dest i.1+i.2.val) = f i.1 i.2.val :=
    eq _ _ i.2.isLt
  obtain ⟨w,p,b⟩ := act.width
  have small : Short (D.pick L).n (fun i => (D.pick L).data i (dest i.1+i.2.val)) :=
    short_of_power (p.pre Sigma.fst) (fun i => by rw [a];exact b _ _)
  exact (ptr.load inRange small).congr a

end MSSC.Edition2.Increment
