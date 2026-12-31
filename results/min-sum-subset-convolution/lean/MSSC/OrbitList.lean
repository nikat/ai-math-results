import MSSC.OrbitWeight
import MSSC.GridSplit

/-! Enumerate the masks supported on a chosen set of coordinates.
Each enabled position doubles the list by toggling one bit. -/
namespace MSSC.RAM.Flow.OrbitK
open Covering

variable {n : Nat} (S : Fin n → Bool)

private def toggle (i : Fin n) (E : Index n) : Index n :=
  ⟨E.val ^^^ 2^i.val,Nat.xor_lt_two_pow E.isLt (Nat.pow_lt_pow_right (by decide) i.isLt)⟩

private theorem toggle_here (i : Fin n) (E : Index n) :
    bitsOf (toggle i E) i = !bitsOf E i := by
  simp only [bitsOf,toggle,Nat.testBit_xor,Nat.testBit_two_pow]
  cases E.val.testBit i.val <;> simp

private theorem toggle_other (i : Fin n) (E : Index n) {j : Fin n} (ne : j ≠ i) :
    bitsOf (toggle i E) j = bitsOf E j := by
  simp [bitsOf,toggle,Nat.testBit_xor,Fin.val_inj,Ne.symm ne]

private theorem toggle_twice (i : Fin n) (E : Index n) : toggle i (toggle i E) = E := by
  apply index_ext
  intro j
  change bitsOf (toggle i (toggle i E)) j = bitsOf E j
  by_cases eq : j = i
  · subst j
    rw [toggle_here,toggle_here,Bool.not_not]
  · rw [toggle_other _ _ eq,toggle_other _ _ eq]

private def expand : List (Fin n) → List (Index n)
  | [] => [⟨0,Nat.two_pow_pos _⟩]
  | i::is =>
    let xs := expand is
    xs ++ xs.map (toggle i)

def reps := expand ((List.finRange n).filter S)

private theorem mem_expand (is : List (Fin n)) (E : Index n) :
    E ∈ expand is ↔ ∀ j, bitsOf E j = true → j ∈ is := by
  induction is generalizing E with
  | nil =>
    constructor
    · intro h
      have eq := List.mem_singleton.mp h
      subst E
      simp [bitsOf]
    · intro none
      apply List.mem_singleton.mpr
      apply index_ext
      intro j
      have off : bitsOf E j = false := Bool.eq_false_iff.mpr (fun h => by
        have := none j h
        contradiction)
      simpa [bitsOf] using off
  | cons i is ih =>
    rw [expand,List.mem_append,List.mem_map]
    constructor
    · rintro (h|⟨x,h,rfl⟩) j hj
      · exact List.mem_cons_of_mem _ ((ih E).mp h j hj)
      · by_cases e : j = i
        · exact List.mem_cons.mpr (.inl e)
        · rw [toggle_other _ _ e] at hj
          exact List.mem_cons_of_mem _ ((ih x).mp h j hj)
    · intro h
      cases hi : bitsOf E i with
      | false =>
        left
        apply (ih E).mpr
        intro j hj
        exact (List.mem_cons.mp (h j hj)).resolve_left (by rintro rfl; simp [hi] at hj)
      | true =>
        refine .inr ⟨toggle i E,(ih _).mpr ?_,toggle_twice i E⟩
        intro j hj
        have ne : j ≠ i := by rintro rfl; simp [toggle_here,hi] at hj
        rw [toggle_other _ _ ne] at hj
        exact (List.mem_cons.mp (h j hj)).resolve_left ne

private theorem expand_nodup (is : List (Fin n)) (nd : is.Nodup) : (expand is).Nodup := by
  induction is with
  | nil => simp [expand]
  | cons i is ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    have off (E : Index n) (h : E ∈ expand is) : bitsOf E i = false :=
      Bool.eq_false_iff.mpr (fun hi => miss ((mem_expand is E).mp h i hi))
    rw [expand,List.nodup_append]
    refine ⟨ih tail,(ih tail).map _ ?_,?_⟩
    · intro x y ne eq
      exact ne (by rw [←toggle_twice i x,eq,toggle_twice])
    · intro x hx y hy eq
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      have bit := off x hx
      rw [eq,toggle_here,off z hz] at bit
      contradiction

theorem reps_nodup : (reps S).Nodup :=
  expand_nodup _ (List.filter_sublist.nodup (List.nodup_finRange _))

theorem reps_length : (reps S).length = 2^wt S := by
  have size (is : List (Fin n)) : (expand is).length = 2^is.length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [expand,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ,Nat.mul_two]
  rw [reps,size,wt,List.countP_eq_length_filter]

theorem mem_reps (E : Index n) :
    E ∈ reps S ↔ ∀ j, bitsOf E j = true → S j = true := by
  simp only [reps,mem_expand,List.mem_filter,List.mem_finRange,true_and]

end MSSC.RAM.Flow.OrbitK
