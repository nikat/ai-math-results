import MSSC.ExactJobs

/-! Raw counts and the final prefix from jobs filtered with a fixed
number of exact modular stages. Repeated cuts retain their multiplicity. -/
namespace MSSC.Covering
open Mixed Cells RAM

variable {n : Nat}

private theorem project_size (i : Index n) (cs : Groups (Cut n)) :
    (project i cs).flatten.length ≤ cs.flatten.length := by
  have eq : (project i cs).flatten =
      (cs.flatten.filter (fun a => decide (a.1 = i))).map Prod.snd := by
    rw [List.filter_flatten,List.map_flatten,List.map_map]
    rfl
  rw [eq,List.length_map]
  exact List.length_filter_le _ _

variable (β : Nat) (f g : Table n) (p : Policy) (J : Nat) (hj : 0 < J) (S : Source n)

theorem exact_occurrences_le (k : Nat) (h : Table n) :
    (selected p (exactTrials β f g k h J hj S)).flatten.length ≤
      (taskCover n p).groups.flatten.length :=
  selected_occurrences_le (exactTrials_complete β f g k h J hj S p)

def exactTagCount (h : Table n) (i : Index n) (b : Int) : Int :=
  tagCount (tags β f g β i) (project i (selected p (exactTrials β f g β h J hj S))) b

theorem exactTagCount_eq (h : Table n) (i : Index n) (b : Int) :
    exactTagCount β f g p J hj S h i b =
      replayCount (exactReplay β f g p J hj S β h) i (tags β f g β i) b :=
  (directRows_tagCount _ _ _ _).symm

theorem exactTagCount_nonneg (h : Table n) (i : Index n) (b : Int) :
    0 ≤ exactTagCount β f g p J hj S h i b := tagCount_nonneg _ _ _

theorem exactTagCount_bound (h : Table n) (i : Index n) :
    exactTagCount β f g p J hj S h i 0 + exactTagCount β f g p J hj S h i 1 ≤
      ↑(taskCover n p).groups.flatten.length := by
  refine Int.le_trans (tagCount_sum_le _ _) (Int.ofNat_le.mpr ?_)
  exact Nat.le_trans (project_size _ _) (exact_occurrences_le β f g p J hj S β h)

def exactPrefix : Table n := scan (replayReport β f g (exactReplay β f g p J hj S)) β

theorem exactPrefix_eq :
    exactPrefix β f g p J hj S = scan (Greedy.reportOnly β f g (taskCover n p)) β :=
  ((exactReplay_valid β f g p J hj S).valid (taskCover n p)).prefix_eq β (Nat.le_succ _)

theorem exactPrefix_spec (hf : Bounded β f) (hg : Bounded β g) :
    Convolution (halfTable β f) (halfTable β g) (exactPrefix β f g p J hj S) := by
  rw [exactPrefix_eq]
  exact scan_half hf hg (Greedy.certified β f g (taskCover n p))

theorem exactTagCount_spec (hf : Bounded β f) (hg : Bounded β g) :
    let h := exactPrefix β f g p J hj S
    ∀ i : Index n,
      (exactTagCount β f g p J hj S h i 0 ≠ 0 ↔ HasLastTag β f g i (h i) 0) ∧
      (exactTagCount β f g p J hj S h i 1 ≠ 0 ↔ HasLastTag β f g i (h i) 1) := by
  dsimp only
  intro i
  have ok := ((exactReplay_valid β f g p J hj S).valid (taskCover n p)) β (Nat.le_refl _)
  change Replays (exactReplay β f g p J hj S β (exactPrefix β f g p J hj S))
    (retained β f g (taskCover n p) β (exactPrefix β f g p J hj S)) at ok
  rw [exactTagCount_eq,exactTagCount_eq,ok.nonzero,ok.nonzero,exactPrefix_eq]
  exact report_last hf hg (Greedy.certified β f g (taskCover n p)) i

theorem exact_countTape (hf : Bounded β f) (hg : Bounded β g) {s : State}
    (pref : ∀ i : Index n, s.mem (recordAddr n i.val) = exactPrefix β f g p J hj S i)
    (counts : ∀ i : Index n, ∀ b : Nat, b < 2 →
      s.mem (recordAddr n i.val + 1 + b) =
        exactTagCount β f g p J hj S (exactPrefix β f g p J hj S) i b) :
    CountTape s β f g := by
  apply ((exactReplay_valid β f g p J hj S).valid (taskCover n p)).countTape hf hg s pref
  intro i b hb
  rw [counts i b hb,exactTagCount_eq]
  rfl

/-- The numerical interface to the linked RAM passes, using only the
prefix and the two raw counts from the independently filtered jobs. -/
theorem exact_atCounts (hf : Bounded β f) (hg : Bounded β g) (core : Program) (steps : Nat)
    (written :
      let s := run core (initial n β f g) steps
      let h := exactPrefix β f g p J hj S
      s.pc = core.length ∧ s.halted = false ∧ s.mem 0 = ↑n ∧ s.mem 1 = ↑β ∧
      (∀ i : Index n, s.mem (recordAddr n i.val) = h i) ∧
      (∀ i : Index n, ∀ b : Nat, b < 2 →
        s.mem (recordAddr n i.val + 1 + b) = exactTagCount β f g p J hj S h i b)) :
    AtCounts core β f g steps := by
  obtain ⟨pc,live,size,bits,pref,counts⟩ := written
  exact ⟨pc,live,size,bits,exact_countTape β f g p J hj S hf hg pref counts⟩

end MSSC.Covering
