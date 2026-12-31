import Std

/-! An increasing scan of candidate moduli. Missing scores are ignored.
On equal scores the earlier candidate remains the winner. -/
namespace MSSC.ExactFilter

abbrev Answer := Option (Nat × Nat)

def update (prev : Answer) (q : Nat) (v : Option Nat) : Answer :=
  match prev, v with
  | old, none => old
  | none, some y => some (q,y)
  | some (p,x), some y => if y < x then some (q,y) else some (p,x)

def scan (f : Nat → Option Nat) : Nat → Answer
  | 0 => none
  | n+1 => update (scan f n) (n+1) (f (n+1))

private theorem update_mem {a : Answer} {r q v : Nat} {y : Option Nat}
    (h : update a r y = some (q,v)) :
    a = some (q,v) ∨ (r = q ∧ y = some v) := by
  cases y with
  | none => exact .inl h
  | some y =>
    cases a with
    | none => exact .inr (by simpa [update] using h)
    | some a =>
      obtain ⟨p,x⟩ := a
      by_cases lt : y < x
      · exact .inr (by simpa [update,lt] using h)
      · exact .inl (by simpa [update,lt] using h)

theorem scan_mem {n q v : Nat} {f : Nat → Option Nat} (h : scan f n = some (q,v)) :
    (0 < q ∧ q ≤ n) ∧ f q = some v := by
  induction n with
  | zero => simp [scan] at h
  | succ n ih =>
    rcases update_mem h with old | ⟨rfl,new⟩
    · obtain ⟨⟨pos,le⟩,eq⟩ := ih old
      exact ⟨⟨pos,Nat.le_succ_of_le le⟩,eq⟩
    · exact ⟨⟨Nat.succ_pos _,Nat.le_refl _⟩,new⟩

theorem scan_le {n q v : Nat} {f : Nat → Option Nat}
    (pos : 0 < q) (le : q ≤ n) (ok : f q = some v) :
    ∃ p x, scan f n = some (p,x) ∧ x ≤ v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan]
    by_cases last : q = n+1
    · subst q
      rw [ok]
      cases scan f n with
      | none => exact ⟨_,_,rfl,Nat.le_refl _⟩
      | some a =>
        obtain ⟨p,x⟩ := a
        by_cases lt : v < x
        · exact ⟨_,_,by rw [update,ite_eq_left lt],Nat.le_refl _⟩
        · exact ⟨p,x,by rw [update,ite_eq_right lt],by omega⟩
    · obtain ⟨p,x,eq,bound⟩ := ih (by omega)
      rw [eq]
      cases f (n+1) with
      | none => exact ⟨_,_,rfl,bound⟩
      | some y =>
        by_cases lt : y < x
        · exact ⟨n+1,y,by rw [update,ite_eq_left lt],by omega⟩
        · exact ⟨p,x,by rw [update,ite_eq_right lt],bound⟩

end MSSC.ExactFilter
