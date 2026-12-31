import MSSC.PackIncrementPrep

/-! A generated list of signed records acts as an increment with
cost proportional to its length. -/
namespace MSSC.Edition2
open Dense.Contraction RAM RAM.Flow Scatter

variable {I U : Type} {S : Scope I} {D : Scope U} {q : U → I}
    {dest L k : I → Nat} {xs : I → List (Nat × Int)}

theorem Scatter.Contributions.grow (g : Contributions S xs) (ctx : Extends S D q) :
    Contributions D (fun i => xs (q i)) := by
  let n := fun i => (xs i).length
  obtain ⟨a,b⟩ := g.get (View.pick S n) g.count.index (fun i => i.2.isLt)
  refine ⟨g.count.grow ctx,?_⟩
  intro J F y c j idx cap
  let z : ∀ i, Fin (n (q (y i))) := fun i => ⟨j i,cap i⟩
  exact ⟨a.useCursor (j:=z) (ctx.trans c.extendsTo) idx,b.useCursor (j:=z) (ctx.trans c.extendsTo) idx⟩

theorem Scatter.Contributions.ofFn {f : ∀ i, Fin (k i) → Nat × Int} (count : Reads S k)
    (ptr : Reads (S.pick k) (fun i => (f i.1 i.2).1))
    (val : Read (S.pick k) (fun i => (f i.1 i.2).2)) :
    Contributions S (fun i => List.ofFn (f i)) := by
  refine ⟨count.congr fun _ => List.length_ofFn.symm,?_⟩
  intro J F y c j idx cap
  have lt (i : J) : j i < k (y i) := by simpa using cap i
  let z : ∀ i, Fin (k (y i)) := fun i => ⟨j i,lt i⟩
  have eq (i : J) : ((List.ofFn (f (y i)))[j i]?.getD (0,0)) = f (y i) (z i) := by
    rw [List.getElem?_eq_getElem (cap i)]
    simp only [List.getElem_ofFn]
    rfl
  simp only [eq]
  exact ⟨ptr.useCursor (j:=z) c.extendsTo idx,val.useCursor (j:=z) c.extendsTo idx⟩

theorem Increment.stream (gen : Contributions S xs) (low : ∀ i, S.h i ≤ dest i)
    (ok : ∀ i x, x ∈ xs i → x.1 < L i) :
    Increment S dest L (fun i => (xs i).length) (fun i => Scatter.sum (xs i)) := by
  constructor
  · obtain ⟨b,B,bound⟩ := gen.width
    refine ⟨_,gen.size.add B,?_⟩
    intro i j
    rw [Nat.pow_add]
    exact Nat.le_trans (sum_bound (bound i) j)
      (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_log2_self))
  intro J F y h H area
  have top (i : J) : F.h i ≤ dest (y i) := by rw [h.same];exact low _
  have ext := Extends.self top
  obtain ⟨w,W,cap⟩ := area.bound
  obtain ⟨out,cmd,eff,frame⟩ :=
    scatterAdd (gen.grow (h.toExtends.trans ext)) (area.output.grow ext) (area.len.grow ext)
      W area.room cap (fun _ => ok _)
  refine ⟨out,cmd,eff,?_⟩
  intro i j hj
  exact frame _ _ (hj.imp_left fun e => Nat.lt_of_lt_of_le e (top i))

end MSSC.Edition2
