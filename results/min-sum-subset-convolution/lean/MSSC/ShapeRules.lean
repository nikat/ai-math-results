import MSSC.TierCore

/-! Encode a first-operand check by its quota plus one. Zero means
that a target slice is unchecked. Any repeated check on the same
positions agrees, including checks on empty slices. -/
namespace MSSC.Covering.Tier.Plan
open Mixed Quota

variable {n : Nat} (s : Plan n) {p q : Part n}

def testQuota (p : Part n) : Nat :=
  ((s.checks.find? (fun q => decide (q.positions = p.positions))).map
    (fun q => q.quota + 1)).getD 0

/-- One placed cut witnesses the consistency of every selected check. -/
theorem checks_layer : ∃ E, Layer s.checks E := by
  have pos : 0 < s.cuts.length := by
    rw [cuts,splitCuts_length]
    exact partCount_pos _
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  exact ⟨_,split_checks s.r s.hp s.len s.sub c hc⟩

theorem check_quota_le (hq : q ∈ s.checks) : q.quota ≤ n := by
  obtain ⟨E,w⟩ := s.checks_layer
  have nd := slices_nd (first s.r) s.hp s.len
  have positions : q.positions.Nodup := (List.pairwise_flatMap.mp nd).1 q (s.sub q hq)
  rw [←w q hq]
  exact Nat.le_trans List.countP_le_length
    (Nat.le_trans (positions.length_le_of_subset (fun i _ => List.mem_finRange i))
      (Nat.le_of_eq List.length_finRange))

theorem check_quota_empty (hq : q ∈ s.checks) (eq : q.positions = []) : q.quota = 0 := by
  obtain ⟨E,w⟩ := s.checks_layer
  rw [←w q hq,eq,List.countP_nil]

theorem check_quota_eq (hq : q ∈ s.checks) (hp : p ∈ s.checks)
    (eq : q.positions = p.positions) : q.quota = p.quota := by
  obtain ⟨E,w⟩ := s.checks_layer
  rw [←w q hq,←w p hp,eq]

theorem testQuota_ne_zero (h : s.testQuota p ≠ 0) :
    ∃ q ∈ s.checks, q.positions = p.positions ∧ s.testQuota p = q.quota + 1 := by
  unfold testQuota at h ⊢
  cases e : s.checks.find? (fun q => decide (q.positions = p.positions)) with
  | none => exact False.elim (h (by rw [e]; rfl))
  | some q =>
    have hq := List.find?_some e
    exact ⟨q,List.mem_of_find?_eq_some e,of_decide_eq_true hq,rfl⟩

theorem testQuota_le (p : Part n) : s.testQuota p ≤ n + 1 := by
  by_cases h : s.testQuota p = 0
  · rw [h]; exact Nat.zero_le _
  obtain ⟨q,hq,_,e⟩ := s.testQuota_ne_zero h
  rw [e]
  exact Nat.succ_le_succ (s.check_quota_le hq)

theorem testQuota_eq (hq : q ∈ s.checks) (eq : q.positions = p.positions) :
    s.testQuota p = q.quota + 1 := by
  unfold testQuota
  cases e : s.checks.find? (fun q => decide (q.positions = p.positions)) with
  | none => exact False.elim (List.find?_eq_none.mp e q hq (decide_eq_true eq))
  | some t =>
    have hq' := List.find?_some e
    have hit : t.positions = p.positions := of_decide_eq_true hq'
    exact congrArg Nat.succ (s.check_quota_eq (List.mem_of_find?_eq_some e) hq (hit.trans eq.symm))

theorem testQuota_zero (p : Part n) :
    s.testQuota p = 0 ↔ ∀ q ∈ s.checks, q.positions ≠ p.positions := by
  constructor
  · intro h q hq e
    rw [s.testQuota_eq hq e] at h
    contradiction
  · intro absent
    apply Classical.byContradiction
    intro ne
    obtain ⟨q,hq,eq,_⟩ := s.testQuota_ne_zero ne
    exact absent q hq eq

theorem leftEnabled_testQuota (a : Mask.Addr s.D.bits) (g : Index n) :
    leftEnabled s.D a g s.tp s.checks = true ↔
      ∀ p ∈ s.tp, s.testQuota p = 0 ∨
        s.testQuota p + p.positions.countP (bitsOf (leftB s.D a g)) =
          1 + p.quota + p.positions.countP (bitsOf (leftA s.D a g)) := by
  rw [leftEnabled_iff]
  constructor
  · intro h p hp
    by_cases absent : s.testQuota p = 0
    · exact Or.inl absent
    obtain ⟨q,hq,eq,v⟩ := s.testQuota_ne_zero absent
    have ok := h q hq p hp eq
    rw [eq] at ok
    exact Or.inr (by omega)
  · intro h q hq p hp eq
    have ok := h p hp
    rw [s.testQuota_eq hq eq] at ok
    rw [eq]
    omega

end MSSC.Covering.Tier.Plan
