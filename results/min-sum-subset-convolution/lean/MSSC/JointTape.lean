import MSSC.JointJobs

/-!
Raw integer counts of the joint filter. The projection is taken after
the cells are closed. Repeated occurrences are counted separately.
No trial can cause an occurrence to be counted twice within one round.
-/
namespace MSSC.Covering
open Mixed Cells RAM
variable {n : Nat}

private theorem flatMap_occurrences {α δ : Type} (xs : List α) (f g : α → Groups δ)
    (le : ∀ x ∈ xs, (f x).flatten.length ≤ (g x).flatten.length) :
    (xs.flatMap f).flatten.length ≤ (xs.flatMap g).flatten.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.flatten_append,List.flatten_append,
      List.length_append,List.length_append]
    exact Nat.add_le_add (le x List.mem_cons_self) (ih (fun y hy => le y (List.mem_cons_of_mem _ hy)))

theorem selected_occurrences_le {r : Cut n → Int} {p : Policy} {choose : Selector r}
    (ok : Complete p choose) :
    (selected p choose).flatten.length ≤ (taskCover n p).groups.flatten.length := by
  rw [← jobs_flatten,List.flatten_eq_flatMap (L := jobs n p),jobs,List.flatMap_assoc,selected]
  apply flatMap_occurrences
  intro q hq
  apply flatMap_occurrences
  intro j hj
  rw [← ok q hq j hj]
  exact finish_occurrences_le _ _

private theorem projection_occurrences_le (i : Index n) (cs : Groups (Cut n)) :
    (project i cs).flatten.length ≤ cs.flatten.length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [project,List.map_cons,List.flatten_cons,List.length_append,List.length_map,
      List.flatten_cons,List.length_append]
    exact Nat.add_le_add (List.length_filter_le _ _) ih

/-- Direct rows have multiplicity one, so even the numerical value,
before testing for zero, agrees with the projected count. -/
theorem directRows_tagCount (cs : Groups (Cut n)) (i : Index n) (cost : Index n → Int)
    (b : Int) : replayCount (cs.map directRow) i cost b = tagCount cost (project i cs) b := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have tests : (fun x : Cut n => decide (x.1 = i ∧ cost x.2 = b)) =
        (fun x : Cut n => decide (cost x.2 = b) && decide (x.1 = i)) := by
      funext x
      simp [Bool.and_comm]
    simp only [replayCount,ReplayRow.total,tagCount,project,List.map_cons,List.sum_cons,
      directRow_count,List.flatten_cons,List.filter_append,List.length_append,
      Int.natCast_add,List.filter_map,List.filter_filter,List.length_map,
      Function.comp_def,tests] at ih ⊢
    rw [ih]

variable (β : Nat) (f g : Table n) (p : Policy) (S : Source n)

theorem joint_occurrences_le (k : Nat) (h : Table n) :
    (selected p (jointTrials β f g k h S)).flatten.length ≤
      (taskCover n p).groups.flatten.length :=
  selected_occurrences_le (jointTrials_complete β f g k h S p)

def jointTagCount (h : Table n) (i : Index n) (b : Int) : Int :=
  tagCount (tags β f g β i) (project i (selected p (jointTrials β f g β h S))) b

theorem jointTagCount_eq (h : Table n) (i : Index n) (b : Int) :
    jointTagCount β f g p S h i b =
      replayCount (jointReplay β f g p S β h) i (tags β f g β i) b :=
  (directRows_tagCount _ _ _ _).symm

theorem jointTagCount_nonneg (h : Table n) (i : Index n) (b : Int) :
    0 ≤ jointTagCount β f g p S h i b := tagCount_nonneg _ _ _

theorem jointTagCount_bound (h : Table n) (i : Index n) :
    jointTagCount β f g p S h i 0 + jointTagCount β f g p S h i 1 ≤
      ↑(taskCover n p).groups.flatten.length := by
  refine Int.le_trans (tagCount_sum_le _ _) (Int.ofNat_le.mpr ?_)
  exact Nat.le_trans (projection_occurrences_le _ _) (joint_occurrences_le β f g p S β h)

def jointPrefix : Table n := scan (replayReport β f g (jointReplay β f g p S)) β

theorem jointPrefix_eq :
    jointPrefix β f g p S = scan (Greedy.reportOnly β f g (taskCover n p)) β :=
  ((jointReplay_valid β f g p S).valid (taskCover n p)).prefix_eq β (Nat.le_succ _)

theorem jointPrefix_spec (hf : Bounded β f) (hg : Bounded β g) :
    Convolution (halfTable β f) (halfTable β g) (jointPrefix β f g p S) := by
  rw [jointPrefix_eq]
  exact scan_half hf hg (Greedy.certified β f g (taskCover n p))

theorem jointTagCount_spec (hf : Bounded β f) (hg : Bounded β g) :
    let h := jointPrefix β f g p S
    ∀ i : Index n,
      (jointTagCount β f g p S h i 0 ≠ 0 ↔ HasLastTag β f g i (h i) 0) ∧
      (jointTagCount β f g p S h i 1 ≠ 0 ↔ HasLastTag β f g i (h i) 1) := by
  dsimp only
  intro i
  have ok := ((jointReplay_valid β f g p S).valid (taskCover n p)) β (Nat.le_refl _)
  change Replays (jointReplay β f g p S β (jointPrefix β f g p S))
    (retained β f g (taskCover n p) β (jointPrefix β f g p S)) at ok
  rw [jointTagCount_eq,jointTagCount_eq,ok.nonzero,ok.nonzero,jointPrefix_eq]
  exact report_last hf hg (Greedy.certified β f g (taskCover n p)) i

theorem joint_countTape (hf : Bounded β f) (hg : Bounded β g) {s : State}
    (pref : ∀ i : Index n, s.mem (recordAddr n i.val) = jointPrefix β f g p S i)
    (counts : ∀ i : Index n, ∀ b : Nat, b < 2 →
      s.mem (recordAddr n i.val + 1 + b) =
        jointTagCount β f g p S (jointPrefix β f g p S) i b) :
    CountTape s β f g := by
  apply ((jointReplay_valid β f g p S).valid (taskCover n p)).countTape hf hg s pref
  intro i b hb
  rw [counts i b hb,jointTagCount_eq]
  rfl

/-- The numerical interface to the linked RAM passes, using only the
prefix and the two raw counts from the independently filtered jobs. -/
theorem joint_atCounts (hf : Bounded β f) (hg : Bounded β g) (core : Program) (steps : Nat)
    (written :
      let s := run core (initial n β f g) steps
      let h := jointPrefix β f g p S
      s.pc = core.length ∧ s.halted = false ∧ s.mem 0 = ↑n ∧ s.mem 1 = ↑β ∧
      (∀ i : Index n, s.mem (recordAddr n i.val) = h i) ∧
      (∀ i : Index n, ∀ b : Nat, b < 2 →
        s.mem (recordAddr n i.val + 1 + b) = jointTagCount β f g p S h i b)) :
    AtCounts core β f g steps := by
  obtain ⟨pc,live,size,bits,pref,counts⟩ := written
  exact ⟨pc,live,size,bits,joint_countTape β f g p S hf hg pref counts⟩

end MSSC.Covering
