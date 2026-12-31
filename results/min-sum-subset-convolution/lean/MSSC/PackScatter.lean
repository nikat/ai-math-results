import MSSC.PackScatterWidth

/-! Accumulate signed records in a disjoint array, in list order.
The output array need not start at zero. -/
namespace MSSC.Edition2.Scatter
open RAM RAM.Flow
variable {I : Type} {S : Scope I} {xs : I → List (Nat × Int)} {L H w : I → Nat}

theorem scatterAdd (gen : Contributions S xs) (addr : Reads S S.h) (_len : Reads S L)
    (W : Poly S.n w) (room : ∀ i, S.h i + L i ≤ H i)
    (old : ∀ i j, j < L i → (S.data i (S.h i+j)).natAbs ≤ 2^w i)
    (ok : ∀ i x, x ∈ xs i → x.1 < L i) :
    ∃ out, Write (S.grow H) out (fun i => (xs i).length) ∧
      (∀ i j, j < L i → out i (S.h i+j) = S.data i (S.h i+j) + sum (xs i) j) ∧
      (∀ i j, j < S.h i ∨ S.h i + L i ≤ j → out i j = S.data i j) := by
  let k := fun i => (xs i).length
  let d := fun i t => accum (S.data i) (S.h i) (L i) ((xs i).take t)
  let D := (S.grow H).within k d
  have high : ∀ i, S.h i ≤ H i := fun i => Nat.le_trans (Nat.le_add_right ..) (room i)
  have ex := Extends.self (S:=S) high
  have ctx : Extends (S.pick k) D id :=
    ex.loop (fun i t j lt => away _ _ _ _ (.inl lt))
  let entry := fun i : Cursor k => ((xs i.1)[i.2.val]?.getD (0,0))
  let ptr := fun i : Cursor k => S.h i.1+(entry i).1
  have lt (i : Cursor k) : (entry i).1 < L i.1 := by
    have h : i.2.val < (xs i.1).length := i.2.isLt
    simpa [entry,List.getElem?_eq_getElem h] using ok _ _ (List.getElem_mem h)
  have inside (i : Cursor k) : ptr i < D.h i :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (lt i) _) (room i.1)
  obtain ⟨b,B,bound⟩ := gen.width
  have size : Short D.n (fun i => D.data i (ptr i)) := by
    apply short_of_power (((W.add (gen.size.add B)).add (Poly.const S.n 1)).pre Sigma.fst)
    intro i
    exact accum_bound (old i.1) (bound i.1) (Nat.le_of_lt Nat.lt_log2_self) i.2.val (lt i)
  obtain ⟨idx,val⟩ := gen.get (View.pick S k) gen.count.index (fun i => i.2.isLt)
  have loc : Reads D ptr := ((addr.view (View.pick S k)).add idx).grow ctx
  have value : Read D (fun i => (entry i).2) := val.grow ctx
  have step : Write D (fun i => d i.1 (i.2.val+1)) (fun _ => 0) := by
    apply (loc.store inside ((loc.load inside size).add value)).congr
    intro i
    exact (change_one _ _ _ (ok i.1) i.2.isLt).symm
  have act := Write.repeatFixed (S:=S.grow H) (T:=fun _ => 0) (d:=d) (k:=k)
    (gen.count.grow ex) (fun _ => empty ..) step
  refine ⟨fun i => accum (S.data i) (S.h i) (L i) (xs i),?_,
    fun _ _ hj => at_index _ _ _ hj, fun _ _ hj => away _ _ _ _ hj⟩
  simpa only [d,k,Nat.zero_add,Nat.one_mul,List.take_length] using act

end MSSC.Edition2.Scatter
