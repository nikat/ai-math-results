import MSSC.PackSelect

/-! Filtering and first occurrence indexing with polynomial bounds
on all loop lengths. The selecting predicate need only run on
entries actually present in the source list. -/
namespace MSSC.Edition2
open IndexCode

variable {A I : Type} [IndexCode A] [Inhabited A] {S : Scope I}
    {k : I → Nat} {xs : I → List A} {f : I → A → Bool}

def PredicateRead (S : Scope I) (xs : I → List A) (f : I → A → Bool) :=
  ∀ {J : Type} {D : Scope J} {p : J → I}, View S D p → ∀ {j : J → A},
    Reads D (fun i => code (j i)) → (∀ i, j i ∈ xs (p i)) →
    Reads D (fun i => (f (p i) (j i)).toNat)

omit [Inhabited A] in
theorem PredicateRead.neg (ok : PredicateRead S xs f) :
    PredicateRead S xs (fun i a => !(f i a)) := by
  intro J E p h j c mem
  exact ((Reads.const _ 1).sub (ok h c mem)).congr fun i => by dsimp only; cases f (p i) (j i) <;> rfl

omit [Inhabited A] in
theorem PredicateRead.eq [BEq A] [LawfulBEq A] {a : I → A}
    (r : Reads S (fun i => code (a i))) :
    PredicateRead S xs (fun i y => y == a i) := by
  intro J E p h j c _
  apply (c.ite_eq (r.view h) (.const _ 1) (.const _ 0)).congr
  intro i
  by_cases e : j i = a (p i)
  · simp [e]
  · rw [ite_eq_right (fun t => e (IndexCode.inj _ _ t))]
    dsimp only
    rw [beq_eq_false_iff_ne.mpr e]; rfl

namespace VectorRead

theorem tally (a : VectorRead S xs) (body : PredicateRead S xs f) :
    Reads S (fun i => ((xs i).filter (f i)).length) := by
  let count := fun i => (xs i).length
  let term := fun i (j : Nat) => (f i ((xs i)[j]?.getD default)).toNat
  have v := View.pick S count
  have entry := a.get v a.length.index
  have h : Reads (S.pick count) (fun y => term y.1 y.2.val) :=
    body v (j:=fun i => (xs i.1)[i.2.val]?.getD default) entry (fun i => Rows.get_mem i.2.isLt)
  exact (a.length.sum (f:=term) a.size h).congr fun _ => Rows.count_selected ..

theorem skip (a : VectorRead S xs) (body : PredicateRead S xs f) (j : Reads S k) :
    Reads S (fun i => Rows.skip (f i) (xs i) (k i)) := by
  let count := fun i => (xs i).length
  have v := View.pick S count
  have pre := (a.view v).take (a.length.index.add (.const _ 1))
  have b : PredicateRead (S.pick count)
      (fun y => (xs y.1).take (y.2.val+1)) (fun y => f y.1) :=
    fun h _ r mem => body (v.trans h) r (fun _ => List.mem_of_mem_take (mem _))
  exact a.length.sum (f:=fun i s => if (((xs i).take (s+1)).filter (f i)).length ≤ k i
    then 1 else 0) a.size ((pre.tally b).ite_le (j.view v) (.const _ 1) (.const _ 0))

theorem filter (a : VectorRead S xs) (body : PredicateRead S xs f) :
    VectorRead S (fun i => (xs i).filter (f i)) := by
  refine ⟨a.tally body,a.size.le (fun _ => List.length_filter_le ..),?_⟩
  intro J E p h j c
  have b : PredicateRead E (fun x => xs (p x)) (fun x => f (p x)) :=
    fun v _ r mem => body (h.trans v) r mem
  exact (a.get h ((a.view h).skip b c)).congr fun i => by rw [Rows.skip_get]

theorem count [BEq A] [LawfulBEq A] (v : VectorRead S xs) {a : I → A}
    (r : Reads S (fun i => code (a i))) :
    Reads S (fun i => (xs i).count (a i)) := by
  apply (v.tally (f:=fun i y => y == a i) (PredicateRead.eq (xs:=xs) r)).congr
  intro i
  rw [List.count_eq_countP,List.countP_eq_length_filter]

theorem idxOf [BEq A] [LawfulBEq A] (v : VectorRead S xs) {a : I → A}
    (r : Reads S (fun i => code (a i))) :
    Reads S (fun i => (xs i).idxOf (a i)) :=
  (v.skip (PredicateRead.eq r) (.const _ 0)).congr fun _ => Rows.skip_index ..

end VectorRead
end MSSC.Edition2
