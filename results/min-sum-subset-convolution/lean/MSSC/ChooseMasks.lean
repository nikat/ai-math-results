import MSSC.ChooseRows
import MSSC.JoinLists

/-! A quota row on distinct bit positions is an ordinary sum of
powers of two, with no carries and no dependence on position order. -/
namespace MSSC.Covering.Quota

variable {n h : Nat} {xs ys : List (Fin n)}

def weights (xs : List (Fin n)) : List Nat :=
  xs.map (fun i => 2^i.val)

theorem mask_add (u v : Fin n → Bool) (sep : ∀ i, u i = true → v i = false) :
    (mask u).val + (mask v).val = (mask (fun i => u i || v i)).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    specialize ih (fun i => u i.succ) (fun i => v i.succ) (fun i => sep i.succ)
    simp only [mask]
    by_cases eq : u 0 = true
    · simp [eq,sep 0 eq]; omega
    · simp [Bool.eq_false_iff.mpr eq]; omega

theorem mask_singleton (i : Fin n) :
    (mask (fun j => decide (i = j))).val = 2^i.val := by
  let a : Index n := ⟨2^i.val,Nat.pow_lt_pow_right (by decide) i.isLt⟩
  suffices mask (fun j => decide (i = j)) = a from congrArg Fin.val this
  apply index_ext
  intro j
  rw [mask_bit]
  change decide (i = j) = (2^i.val).testBit j.val
  simp [Nat.testBit_two_pow,Fin.val_inj]

theorem weights_sum (nd : xs.Nodup) :
    (weights xs).sum = (mask (fun i => decide (i ∈ xs))).val := by
  induction xs with
  | nil =>
    have eq : mask (fun i : Fin n => decide (i ∈ ([] : List (Fin n)))) =
        (⟨0,Nat.two_pow_pos _⟩ : Index n) := by
      apply index_ext
      intro i
      rw [mask_bit]
      simp
    rw [eq]
    rfl
  | cons i xs ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    have sep (j : Fin n) : decide (i = j) = true → decide (j ∈ xs) = false := by
      intro h
      rw [←of_decide_eq_true h,decide_eq_false off]
    rw [weights,List.map_cons,List.sum_cons,←weights,ih tail,←mask_singleton i,mask_add _ _ sep]
    apply congrArg (fun b : Fin n → Bool => (mask b).val)
    funext j
    simp [eq_comm]

theorem weights_sum_lt (nd : xs.Nodup) : (weights xs).sum < 2^n := by
  rw [weights_sum nd]
  exact Fin.isLt _

theorem weights_bit (nd : xs.Nodup) (i : Fin n) :
    (weights xs).sum.testBit i.val = decide (i ∈ xs) := by
  rw [weights_sum nd,mask_bit]

theorem rows_weights (xs : List (Fin n)) (h : Nat) :
    rows (weights xs) h = (rows xs h).map weights := by
  induction xs generalizing h with
  | nil => cases h <;> rfl
  | cons i xs ih =>
    cases h with
    | zero => rfl
    | succ h =>
      rw [weights,List.map_cons,←weights,rows,ih,ih,rows,List.map_append,List.map_map,
        List.map_map]
      rfl

/-- Popcount by restricting the coordinate list to the set bits. -/
theorem pop_eq (f : Fin n → Bool) : Join.pop f = ((List.finRange n).filter f).length := by
  have mapped : (List.finRange n).map f = List.ofFn f := by simp [List.finRange,Function.comp_def]
  rw [Join.pop,←mapped,List.countP_map,List.countP_eq_length_filter]
  rfl

theorem selected_length (nd : xs.Nodup) (f : Fin n → Bool)
    (all : ∀ i, f i = true → i ∈ xs) :
    (xs.filter f).length = Join.pop f := by
  rw [pop_eq]
  apply List.Perm.length_eq
  apply Join.perm_of_nodup (List.filter_sublist.nodup nd)
    (List.filter_sublist.nodup (List.nodup_finRange _))
  intro i
  rw [List.mem_filter,List.mem_filter]
  exact ⟨fun h => ⟨List.mem_finRange _,h.2⟩,fun h => ⟨all _ h.2,h.2⟩⟩

private theorem canonical (nd : xs.Nodup) (sub : ys.Sublist xs) (f : Fin n → Bool)
    (eq : ∀ i, f i = true ↔ i ∈ ys) : ys = xs.filter f := by
  have fixed : ys.filter f = ys :=
    List.filter_eq_self.mpr fun i hi => (eq i).mpr hi
  have incl := sub.filter f
  rw [fixed] at incl
  apply incl.eq_of_length
  apply List.Perm.length_eq
  apply Join.perm_of_nodup (sub.nodup nd) (List.filter_sublist.nodup nd)
  intro i
  rw [List.mem_filter]
  exact ⟨fun h => ⟨sub.subset h,(eq i).mpr h⟩,fun h => (eq i).mp h.2⟩

theorem rows_sum_nodup (nd : xs.Nodup) (h : Nat) :
    ((rows (weights xs) h).map List.sum).Nodup := by
  rw [rows_weights,List.map_map,List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply (rows_nodup nd h).imp_of_mem
  intro u v hu hv ne eq
  have su := (mem_rows.mp hu).1
  have sv := (mem_rows.mp hv).1
  change (weights u).sum = (weights v).sum at eq
  let f := fun i : Fin n => (weights v).sum.testBit i.val
  have eu (i : Fin n) : f i = true ↔ i ∈ u := by
    rw [show f i = _ from (congrArg (fun x : Nat => x.testBit i.val) eq.symm).trans
      (weights_bit (su.nodup nd) i),decide_eq_true_eq]
  have ev (i : Fin n) : f i = true ↔ i ∈ v := by
    unfold f
    rw [weights_bit (sv.nodup nd),decide_eq_true_eq]
  exact ne ((canonical nd su f eu).trans (canonical nd sv f ev).symm)

theorem rows_sum_lt (nd : xs.Nodup) {v : Nat}
    (mem : v ∈ (rows (weights xs) h).map List.sum) : v < 2^n := by
  rw [rows_weights,List.map_map] at mem
  obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp mem
  exact weights_sum_lt ((mem_rows.mp hy).1.nodup nd)

theorem mem_rows_sum (nd : xs.Nodup) (h : Nat) (x : Index n) :
    x.val ∈ (rows (weights xs) h).map List.sum ↔
      (∀ i, bitsOf x i = true → i ∈ xs) ∧ Join.pop (bitsOf x) = h := by
  rw [rows_weights,List.map_map,List.mem_map]
  constructor
  · rintro ⟨ys,hy,eq⟩
    obtain ⟨sub,len⟩ := mem_rows.mp hy
    change (weights ys).sum = x.val at eq
    have mem (i : Fin n) : bitsOf x i = true ↔ i ∈ ys := by
      rw [bitsOf,←eq,weights_bit (sub.nodup nd),decide_eq_true_eq]
    have all (i : Fin n) (hi : bitsOf x i = true) := sub.subset ((mem i).mp hi)
    exact ⟨all,(selected_length nd _ all).symm.trans
      ((congrArg List.length (canonical nd sub _ mem).symm).trans len)⟩
  · rintro ⟨all,len⟩
    refine ⟨xs.filter (bitsOf x),mem_rows.mpr ⟨List.filter_sublist,
      (selected_length nd _ all).trans len⟩,?_⟩
    change (weights _).sum = x.val
    rw [weights_sum (List.filter_sublist.nodup nd)]
    apply congrArg Fin.val
    apply index_ext
    intro i
    rw [mask_bit,Bool.eq_iff_iff,decide_eq_true_eq,List.mem_filter]
    exact ⟨And.right,fun hi => ⟨all _ hi,hi⟩⟩

end MSSC.Covering.Quota
