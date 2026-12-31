import MSSC.PackCompact

/-! A canonical filtered range with polynomial time random access,
using the RAM dictionary once. -/
namespace MSSC.Edition2.Sort
open RAM RAM.Flow

variable {I : Type} {S : Scope I} {n w H : I → Nat} {p : I → Nat → Bool}

theorem marked_length (n w : Nat) (p : Nat → Bool) : (marked n w p).length = n := by
  simp [marked]

theorem generate (count : Reads S n)
    (make : Reads (S.pick n) (fun i => mark (w i.1) (p i.1) i.2.val)) :
    Records S (fun i => marked (n i) (w i) (p i)) := by
  refine ⟨count.congr (fun _ => (marked_length ..).symm),?_⟩
  intro U D q ctx j idx lt
  have cap (i : U) : j i < n (q i) := by simpa only [marked_length] using lt i
  apply (make.useCursor (j:=fun i => ⟨j i,cap i⟩) ctx.extendsTo idx).congr
  intro i
  rw [List.getElem?_eq_getElem (lt i)]
  simp [marked]

theorem compact (count : Reads S n) (bits : Reads S w) (small : Poly S.n w)
    (size : ∀ i, n i ≤ 2^w i)
    (make : Reads (S.pick n) (fun i => mark (w i.1) (p i.1) i.2.val))
    (base : Reads S S.h) (room : ∀ i, S.h i + 2*n i+1 ≤ H i) :
    ∃ mem, Write (S.grow H) mem n ∧
      (∀ i j, j < S.h i ∨ S.h i + 2*n i+1 ≤ j → mem i j = S.data i j) ∧
      Records ((S.grow H).update mem) (fun i => (List.range (n i)).filter (p i)) := by
  have gen := generate count make
  obtain ⟨ys,mem,cmd,ok,frame,get⟩ := prepare_lookup gen (bits.add (.const _ 1))
    (small.add (.const _ 1)) (fun i => mark_lt (size i)) base
    (fun i => by rw [marked_length];exact room i)
  let D := (S.grow H).update mem
  have width : Reads D w := bits.grow (q:=id)
    ⟨id,fun _ _ => rfl,fun _ => rfl,fun i => by
      change S.h i ≤ H i
      have := room i
      omega,fun i j hj => frame _ _ (.inl hj)⟩
  have r : Records D (fun i => lookup (ys i) 0 (w i)) :=
    get (q:=id) ⟨id,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
      (.const _ 0) width small
  have eq : (fun i => lookup (ys i) 0 (w i)) =
      (fun i => (List.range (n i)).filter (p i)) :=
    funext fun i => compact_eq (size i) (ok i).1 (ok i).2.1
  rw [eq] at r
  simp only [marked_length] at cmd frame
  exact ⟨mem,cmd,frame,r⟩

end MSSC.Edition2.Sort
