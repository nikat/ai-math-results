import MSSC.DocketLinked

/-! Consecutive addresses for the words of a data tape. -/
namespace MSSC.RAM.Flow.MountK

def words : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | a, x :: xs => (a,x) :: words (a+1) xs

variable (a : Nat) (xs : List Nat)

theorem words_length : (words a xs).length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [words,List.length_cons,ih,List.length_cons]

theorem words_mem (j : Nat) :
    j ∈ (words a xs).map Prod.fst ↔ a ≤ j ∧ j < a+xs.length := by
  induction xs generalizing a with
  | nil => simp [words]
  | cons x xs ih =>
    rw [words,List.map_cons,List.mem_cons,ih,List.length_cons]
    change j = a ∨ _ ↔ _
    omega

theorem words_nodup : ((words a xs).map Prod.fst).Nodup := by
  induction xs generalizing a with
  | nil => simp [words]
  | cons x xs ih =>
    rw [words,List.map_cons,List.nodup_cons,words_mem]
    exact ⟨fun h => Nat.not_succ_le_self a h.1,ih _⟩

theorem words_val {p : Nat × Nat} (h : p ∈ words a xs) : p.2 ∈ xs := by
  induction xs generalizing a with
  | nil => simp [words] at h
  | cons x xs ih =>
    rw [words,List.mem_cons] at h
    rcases h with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ ht)

theorem words_tape (m : Mem) (ok : ∀ p ∈ words a xs, m p.1 = p.2) :
    QuotaK.Tape m a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    rw [words] at ok
    exact ⟨ok _ List.mem_cons_self,ih _ (fun p hp => ok p (List.mem_cons_of_mem _ hp))⟩

end MSSC.RAM.Flow.MountK
