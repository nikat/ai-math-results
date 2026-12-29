import HeapBounds.PhysicalOrder

/-! Distinct original labels turn non-strict heap comparisons into
the strict order predicates of the posterior forest. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Truncation.Concrete Encoding Upper Upper.Realization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false


variable {v : Val} {d : ℕ} {t : Heap}

theorem strict (h : Valid v d t) (n : Different v t.keys) : sharp v t := by
  induction h with
  | @tip x => trivial
  | @node a b x d m i j p q r l k =>
    rw [Heap.keys_node] at n
    have a' := l n.tail.sides.1
    have b' := k n.tail.sides.2
    have p' := n.head (List.mem_append_left _ a.mem) p
    have q' := n.head (List.mem_append_right _ b.mem) q
    have ne : m ≠ .Q := by intro e; subst m; exact r
    rw [sharp,ite_eq_right ne]
    refine ⟨a',b',p',q',?_⟩
    cases m with
    | U => trivial
    | Q => contradiction
    | D => exact n.tail.cross a.mem b.mem r
    | E0 | E1 =>
      obtain ⟨d1,d2,rfl,dir⟩ := r
      refine ⟨n.tail.cross a.mem b.mem d1,?_⟩
      cases i with
      | @node e f y _ m _ _ _ _ t' =>
        change m = .D at dir
        subst m
        have h : v f.root ≤ v e.root := t'
        rw [HeldVisit.crown,max_eq_left h] at d2
        have l : e.root ∈ (Heap.node y .D e f).keys := Heap.sub_l _ _ _ _ e.mem
        first
        | exact n.tail.cross l b.mem d2
        | exact lt_of_le_of_ne d2 (by
            have m := n.tail
            rw [Different,List.map_append,List.nodup_append] at m
            exact m.2.2 _ (List.mem_map_of_mem l) _ (List.mem_map_of_mem b.mem))
  | @due x a b p q c k =>
    rw [Heap.keys_node] at n
    refine ⟨?_,k n.tail.sides.2,n.head (List.mem_append_right _ b.mem) c⟩
    cases p with
    | @mk r i j ji ix rx =>
      have m : Different v [r,i,j] := n.tail.sides.1
      exact ⟨n.head (List.mem_append_left _ List.mem_cons_self) rx,
        n.head (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) ix,
        m.tail.head List.mem_cons_self ji⟩

theorem rank_strict {n : ℕ} {σ : Ranks n} (h : Valid (value σ) d t)
    (p : t.keys.Perm (List.range n)) : sharp (value σ) t := by
  refine strict h (List.Nodup.map_on ?_ (p.symm.nodup List.nodup_range))
  intro i hi j hj a
  rw [value,dite_eq_left (List.mem_range.mp (p.mem_iff.mp hi)),
    value,dite_eq_left (List.mem_range.mp (p.mem_iff.mp hj))] at a
  exact congrArg Fin.val (σ.injective (Fin.ext a))
end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.rank_strict
