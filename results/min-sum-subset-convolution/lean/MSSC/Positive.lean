import MSSC.Dispatch

/-!
It suffices to construct the counting program for positive n and β.
Both exceptional families are solved from the true RAM input. The same
fixed wrapper handles them for any choice of the positive case program.
-/
namespace MSSC.RAM
variable {n β : Nat} {f g : Table n}

theorem empty_universe (core : Program) {f g : Table 0}
    (hf : Bounded β f) (hg : Bounded β g) :
    let t := run (linked (dispatch core)) (initial 0 β f g) (72 + 6*β)
    t.halted = true ∧ Convolution f g (output 0 t) ∧
    t.elapsed = (72+6*β)*(β+10)^2 ∧ t.high = 71 ∧ t.width = β+10 := by
  obtain ⟨h,w,m,e⟩ := dispatch_empty core hf hg
  have sum : 1 + scalarSteps β + tailSteps 0 β = 72 + 6*β := by
    rw [tailSteps_eq]; unfold scalarSteps; simp; omega
  obtain ⟨stop,out,time,high,width⟩ := h.finish hf hg
  rw [sum] at stop out time high width
  refine ⟨stop,out,time.trans ?_,high.trans ?_,width.trans w⟩
  · rw [e,w,← Nat.add_mul,sum]
  · rw [m]; decide

theorem zero_width (core : Program) (hn : 0 < n)
    (hf : Bounded 0 f) (hg : Bounded 0 g) :
    let t := run (linked (dispatch core)) (initial n 0 f g) (26 + 3*n + 29*2^n)
    t.halted = true ∧ Convolution f g (output n t) ∧
    t.elapsed = (26 + 3*n + 29*2^n)*(n+10)^2 ∧ t.high = 65+6*2^n ∧ t.width = n+10 := by
  obtain ⟨h,w,m,e⟩ := dispatch_zero core hn hf hg
  have sum : 2 + tailSteps n 0 = 26 + 3*n + 29*2^n := by rw [tailSteps_eq]; omega
  obtain ⟨stop,out,time,high,width⟩ := h.finish hf hg
  rw [sum] at stop out time high width
  refine ⟨stop,out,time.trans ?_,high.trans ?_,width.trans w⟩
  · rw [e,w,← Nat.add_mul,sum]
  · rw [m]; unfold reserveEnd; omega

/-- The remaining arithmetic task, with both boundary cases removed. -/
def PositiveCore : Prop :=
  ∃ (core : Program) (d w : Nat) (e : Nat → Nat),
    Schedule.Sublinear e ∧
    ∀ (n β : Nat), 0 < n → 0 < β → ∀ (f g : Table n), Bounded β f → Bounded β g →
    ∃ k : Nat, let s := run core (initial n β f g) k
               AtCounts core β f g k ∧ s.width ≤ (n+β+2)^w ∧
               k ≤ (n+β+2)^d * 2^(1484513816*n/1000000000 + e n) ∧
               s.high ≤ (n+β+2)^d * 2^(1371616630*n/1000000000 + e n)

private theorem guard_budget {k m a d : Nat} (n β : Nat)
    (rate : n ≤ a) (x : k ≤ (n+β+2)^d * 2^a)
    (y : m ≤ k + 80*(n+β+2) + 6*2^n) :
    m ≤ (n+β+2)^(d+8) * 2^a := by
  let P := n+β+2
  have p2 : 2 ≤ P := by unfold P; omega
  have one : 1 ≤ P^d := Nat.pow_pos (by omega)
  have two : 1 ≤ 2^n := Nat.pow_pos (by decide)
  have pad : 128 ≤ P^7 := Nat.pow_le_pow_left p2 7
  have under : 2^n ≤ P^d * 2^a := by
    have h := Nat.mul_le_mul one (Nat.pow_le_pow_right (by decide : 0 < 2) rate)
    rwa [Nat.one_mul] at h
  have mul1 := Nat.mul_le_mul_left P (Nat.le_trans two under)
  have mul2 := Nat.mul_le_mul_right (P^d * 2^a) p2
  have room := Nat.mul_le_mul_right (P * (P^d * 2^a)) pad
  have rearrange : P^(d+8) * 2^a = P^7 * (P * (P^d * 2^a)) := by
    rw [Nat.pow_add, Nat.pow_succ P 7]; ac_rfl
  change m ≤ P^(d+8) * 2^a
  rw [rearrange]
  unfold P at *
  omega

private theorem word_budget (n β w : Nat) : n+β+10 ≤ (n+β+2)^(w+4) := by
  let P := n+β+2
  have p2 : 2 ≤ P := by unfold P; omega
  have h : 8 ≤ P^(w+3) := Nat.le_trans (Nat.pow_le_pow_left p2 3)
    (Nat.pow_le_pow_right (by omega) (by omega))
  have u := Nat.mul_le_mul_right P h
  rw [Nat.pow_succ _ (w+3)]
  unfold P at *
  omega

theorem countCore_of_positive (p : PositiveCore) : CountCore := by
  obtain ⟨core,d,w,e,he,works⟩ := p
  refine ⟨dispatch core,d+8,w+4,e,he,?_⟩
  intro n β f g hf hg
  have time : n ≤ 1484513816*n/1000000000 + e n := by omega
  have mem : n ≤ 1371616630*n/1000000000 + e n := by omega
  have width := word_budget n β w
  by_cases hn : n = 0
  · subst n
    obtain ⟨ready,word,space,_⟩ := dispatch_empty core hf hg
    refine ⟨_,ready,?_,guard_budget 0 β time (Nat.zero_le _) ?_,
      guard_budget 0 β mem (Nat.zero_le _) ?_⟩
    · rw [word]; omega
    · unfold scalarSteps; omega
    · rw [space]; omega
  by_cases hb : β = 0
  · subst β
    obtain ⟨ready,word,space,_⟩ := dispatch_zero core (by omega) hf hg
    refine ⟨_,ready,?_,guard_budget n 0 time (Nat.zero_le _) ?_,
      guard_budget n 0 mem (Nat.zero_le _) ?_⟩
    · rw [word]; omega
    · omega
    · rw [space]; omega
  obtain ⟨k,h,word,ts,ms⟩ := works n β (by omega) (by omega) f g hf hg
  obtain ⟨ready,rwth,rm⟩ := dispatch_positive (by omega) (by omega) h
  refine ⟨_,ready,?_,guard_budget n β time ts (by omega),guard_budget n β mem ms ?_⟩
  · rw [rwth]
    exact Nat.le_trans word (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [rm]; omega

theorem producer_of_positive (p : PositiveCore) : Producer :=
  producer_of_countCore (countCore_of_positive p)

theorem backend_of_positive (p : PositiveCore) : MixedBackend :=
  backend_of_producer (producer_of_positive p)

theorem main_of_positive (p : PositiveCore) : MainClaim :=
  main_of_producer (producer_of_positive p)

end MSSC.RAM
