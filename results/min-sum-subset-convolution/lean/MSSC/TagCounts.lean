import MSSC.LastRound
import MSSC.Greedy

/-!
Use unnormalized integer counts on the cells actually retained in the last
round. Repeated occurrences contribute separately. Closing a cell once and
retrying only pending cells bounds even the combined counts by the number
of original occurrences, independently of the number of trials.
-/

namespace MSSC.RAM
open Mixed Cells
variable {α : Type} {n : Nat}

/-- Integer word before normalization. No duplicate elimination. -/
def tagCount (cost : α → Int) (cs : Groups α) (b : Int) : Int :=
  ↑(cs.flatten.filter (fun i => decide (cost i = b))).length

theorem tagCount_nonneg (cost : α → Int) (cs : Groups α) (b : Int) :
    0 ≤ tagCount cost cs b := Int.natCast_nonneg _

theorem tagCount_ne_zero (cost : α → Int) (cs : Groups α) (b : Int) :
    tagCount cost cs b ≠ 0 ↔ cs.flatten.any (fun i => decide (cost i = b)) = true := by
  unfold tagCount
  rw [List.any_eq_true]
  constructor
  · intro h
    have ne : (cs.flatten.filter (fun i => decide (cost i = b))) ≠ [] := by
      intro eq
      rw [eq] at h
      exact h rfl
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨i, List.mem_filter.mp hi⟩
  · rintro ⟨i, hi⟩ eq
    have nil := List.length_eq_zero_iff.mp (Int.ofNat_inj.mp eq)
    exact List.ne_nil_of_mem (List.mem_filter.mpr hi) nil

private theorem disjoint_tag_length (cost : α → Int) (xs : List α) :
    (xs.filter (fun i => decide (cost i = 0))).length +
    (xs.filter (fun i => decide (cost i = 1))).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter_cons, List.length_cons, decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem tagCount_sum_le (cost : α → Int) (cs : Groups α) :
    tagCount cost cs 0 + tagCount cost cs 1 ≤ ↑cs.flatten.length := by
  unfold tagCount
  have := disjoint_tag_length cost cs.flatten
  omega

private theorem split_bound {r : α → Int} (t : Trial r) (cs : Groups α) :
    (closed t cs).flatten.length + (pending t cs).flatten.length ≤ cs.flatten.length := by
  induction cs with
  | nil => simp [closed, pending]
  | cons c cs ih =>
    have hl := List.length_filter_le t.keep c
    cases ok : good t c <;>
      simp [closed, pending, ok] at ih ⊢ <;> omega

theorem finish_occurrences_le {r : α → Int} (ts : List (Trial r)) (cs : Groups α) :
    (finish ts cs).flatten.length ≤ cs.flatten.length := by
  induction ts generalizing cs with
  | nil =>
    have h := split_bound (Trial.exact r) cs
    simp only [finish, passes, List.nil_append]
    omega
  | cons t ts ih =>
    have h := split_bound t cs
    have h' := ih (pending t cs)
    have step : finish (t :: ts) cs = closed t cs ++ finish ts (pending t cs) := by
      simp [finish, passes, List.append_assoc]
    rw [step, List.flatten_append, List.length_append]
    omega

private theorem project_bound (i : Index n) (cs : Groups (Cut n)) :
    (project i cs).flatten.length ≤ cs.flatten.length := by
  induction cs with
  | nil => simp [project]
  | cons c cs ih =>
    have hl := List.length_filter_le (fun a : Cut n => decide (a.1 = i)) c
    simp [project] at ih ⊢
    omega

def planTagCount (β : Nat) (f g : Table n) (P : Plan n) (h : Table n)
    (i : Index n) (b : Int) : Int :=
  tagCount (tags β f g β i)
    (project i (finish (P.trials β h (residual β f g β h)) (P.cover β h).groups)) b

/-- Only cells closed by the modular trials. No final exact scan. -/
def greedyTagCount (β : Nat) (f g : Table n) (cover : Cover (@Legal n)) (h : Table n)
    (i : Index n) (b : Int) : Int :=
  let w := Greedy.inputForm β f g β (residual β f g β h)
  tagCount (tags β f g β i)
    (project i (passes (Greedy.trials w cover.groups) cover.groups).1) b

theorem planTagCount_nonneg (β : Nat) (f g : Table n) (P : Plan n) (h : Table n)
    (i : Index n) (b : Int) : 0 ≤ planTagCount β f g P h i b :=
  tagCount_nonneg _ _ _

theorem greedyTagCount_nonneg (β : Nat) (f g : Table n) (cover : Cover (@Legal n))
    (h : Table n) (i : Index n) (b : Int) : 0 ≤ greedyTagCount β f g cover h i b :=
  tagCount_nonneg _ _ _

theorem greedyTagCount_eq (β : Nat) (f g : Table n) (cover : Cover (@Legal n))
    (h : Table n) (i : Index n) (b : Int) :
    greedyTagCount β f g cover h i b = planTagCount β f g (Greedy.plan β f g cover) h i b := by
  simp only [greedyTagCount, planTagCount, Greedy.plan, (Greedy.complete _ _).2]

theorem planTagCount_bound (β : Nat) (f g : Table n) (P : Plan n) (h : Table n)
    (i : Index n) :
    planTagCount β f g P h i 0 + planTagCount β f g P h i 1 ≤
      ↑(P.cover β h).groups.flatten.length := by
  refine Int.le_trans (tagCount_sum_le _ _) (Int.ofNat_le.mpr ?_)
  exact Nat.le_trans (project_bound _ _) (finish_occurrences_le _ _)

theorem greedyTagCount_bound (β : Nat) (f g : Table n) (cover : Cover (@Legal n))
    (h : Table n) (i : Index n) :
    greedyTagCount β f g cover h i 0 + greedyTagCount β f g cover h i 1 ≤
      ↑cover.groups.flatten.length := by
  rw [greedyTagCount_eq, greedyTagCount_eq]
  exact planTagCount_bound β f g (Greedy.plan β f g cover) h i

theorem planTagCount_spec (β : Nat) (f g : Table n) (P : Plan n)
    (hf : Bounded β f) (hg : Bounded β g) :
    let h := scan (report β f g P) β
    ∀ i : Index n,
      (planTagCount β f g P h i 0 ≠ 0 ↔ HasLastTag β f g i (h i) 0) ∧
      (planTagCount β f g P h i 1 ≠ 0 ↔ HasLastTag β f g i (h i) 1) := by
  intro h i
  unfold planTagCount
  rw [tagCount_ne_zero, tagCount_ne_zero]
  exact report_last hf hg (report_certified β f g P) i

theorem greedyTagCount_spec (β : Nat) (f g : Table n) (cover : Cover (@Legal n))
    (hf : Bounded β f) (hg : Bounded β g) :
    let h := scan (Greedy.reportOnly β f g cover) β
    ∀ i : Index n,
      (greedyTagCount β f g cover h i 0 ≠ 0 ↔ HasLastTag β f g i (h i) 0) ∧
      (greedyTagCount β f g cover h i 1 ≠ 0 ↔ HasLastTag β f g i (h i) 1) := by
  rw [Greedy.report_eq]
  intro h i
  rw [greedyTagCount_eq, greedyTagCount_eq]
  exact planTagCount_spec β f g (Greedy.plan β f g cover) hf hg i

end MSSC.RAM
