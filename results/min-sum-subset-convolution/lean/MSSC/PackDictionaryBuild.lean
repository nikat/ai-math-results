import MSSC.PackLowerBound
import MSSC.PackSort
import MSSC.PackGrowArray

/-! Generate a block, sort it and keep every earlier logical cell.
Only the extra tail of the enlarged memory is temporary space. -/
namespace MSSC.Edition2.Sort
open RAM RAM.Flow

variable {I : Type} {S : Scope I} {width H : I → Nat} {xs : I → List Nat}

structure Records (S : Scope I) (xs : I → List Nat) : Prop where
  count : Reads S (fun i => (xs i).length)
  get : ∀ {U : Type} {D : Scope U} {q : U → I}, View S D q →
    ∀ {j : U → Nat}, Reads D j → (∀ i, j i < (xs (q i)).length) →
      Reads D (fun i => (xs (q i))[j i]?.getD 0)

theorem Records.view (gen : Records S xs) {U : Type} {D : Scope U} {q : U → I}
    (h : View S D q) : Records D (fun i => xs (q i)) :=
  ⟨gen.count.view h,fun sub => gen.get (h.trans sub)⟩

theorem prepare (gen : Records S xs) (bits : Reads S width) (cap : Poly S.n width)
    (bound : ∀ i x, x ∈ xs i → x < 2^width i)
    (base : Reads S S.h) (room : ∀ i, S.h i + 2*(xs i).length+1 ≤ H i) :
    ∃ (ys : I → List Nat) (mem : I → Mem),
      Write (S.grow H) mem (fun i => (xs i).length) ∧
      (∀ i, (xs i).Perm (ys i) ∧ (ys i).Pairwise (· ≤ ·) ∧ Stored (mem i) (S.h i) (ys i)) ∧
      (∀ i j, j < S.h i ∨ S.h i + 2*(xs i).length+1 ≤ j → mem i j = S.data i j) := by
  let k := fun i => (xs i).length
  let src := fun i => lay (S.data i) (S.h i) (xs i)
  let D := (S.grow H).update src
  have high : ∀ i, S.h i ≤ H i := fun i => by have := room i; omega
  have write : Write (S.grow H) src k := by
    apply Write.generate (f:=fun i => val (xs i)) (Extends.self high) base gen.count
      (fun _ => Nat.le_refl _) (fun i => by change S.h i + (xs i).length ≤ H i; have := room i; omega)
    exact gen.get (View.pick S k) gen.count.index (fun i => i.2.isLt)
  have ext : Extends S D id :=
    ⟨id,fun _ _ => rfl,fun _ => rfl,high,fun _ _ lt => ite_eq_right (by simp only [id_eq] at lt; omega)⟩
  have count : Reads D (fun i => (xs i).length) := gen.count.grow ext
  obtain ⟨ys,mem,sort,good⟩ := program (S:=D) (xs:=xs) (base:=S.h)
    (base.grow ext) (bits.grow ext) count cap bound room (fun _ => in_lay _ _ _)
  refine ⟨ys,mem,?_,fun i => ⟨(good i).1,(good i).2.1,(good i).2.2.1⟩,?_⟩
  · exact (write.seq sort).reprice (Poly.const _ 2) (fun i => by unfold k; omega)
  · intro i j hj
    rw [(good i).2.2.2 j hj]
    exact ite_eq_right (by omega)

end MSSC.Edition2.Sort
