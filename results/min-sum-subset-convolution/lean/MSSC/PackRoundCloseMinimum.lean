import MSSC.PackRoundCloseBits

/-! Accumulating decoded entries at one output address. The initial
value is a parameter so that several banks can share the same table. -/
namespace MSSC.Edition2.Rounds

def runningMin (initial : Nat) (entry : Nat → Nat) : Nat → Nat
  | 0 => initial
  | i+1 => min (runningMin initial entry i) (entry i)

theorem runningMin_le_iff (initial : Nat) (entry : Nat → Nat) (r b : Nat) :
    runningMin initial entry r ≤ b ↔ initial ≤ b ∨ ∃ i < r, entry i ≤ b := by
  induction r with
  | zero => simp [runningMin]
  | succ r ih =>
    rw [runningMin,show ∀ x y : Nat, min x y ≤ b ↔ x ≤ b ∨ y ≤ b by intros; omega,ih]
    constructor
    · rintro ((h|⟨i,lt,u⟩)|v)
      · exact Or.inl h
      · exact Or.inr ⟨i,by omega,u⟩
      · exact Or.inr ⟨r,Nat.lt_succ_self _,v⟩
    · rintro (h|⟨i,lt,u⟩)
      · exact Or.inl (Or.inl h)
      · by_cases e : i = r
        · exact Or.inr (e ▸ u)
        · exact Or.inl (Or.inr ⟨i,by omega,u⟩)

theorem runningMin_le (initial : Nat) (entry : Nat → Nat) (r : Nat) :
    runningMin initial entry r ≤ initial :=
  (runningMin_le_iff ..).mpr (Or.inl (Nat.le_refl _))

variable {C K n : Nat} {live done : Nat → Fin C → Bool}
    {entry : Nat → Nat} {hit : Fin C → Fin K → Prop} {bit : Fin C → Fin K → Nat}

theorem History.collect (h : History n live done) (enough : C < 2^n)
    (initial : Nat) {b : Nat}
    (step : ∀ i < n, entry i ≤ b ↔ ∃ c u, (done i c = true ∧ hit c u) ∧ bit c u ≤ b) :
    runningMin initial entry n ≤ b ↔
      initial ≤ b ∨ ∃ c u, hit c u ∧ bit c u ≤ b := by
  rw [runningMin_le_iff]
  apply or_congr_right
  constructor
  · rintro ⟨i,lt,le⟩
    obtain ⟨c,u,⟨_,p⟩,k⟩ := (step i lt).mp le
    exact ⟨c,u,p,k⟩
  · rintro ⟨c,u,p,k⟩
    obtain ⟨i,lt,on,_⟩ := h.once enough c
    exact ⟨i,lt,(step i lt).mpr ⟨c,u,⟨on,p⟩,k⟩⟩

theorem History.collect_empty (h : History n live done) (enough : C < 2^n)
    {b : Nat} (k : b ≤ 2)
    (step : ∀ i < n, entry i ≤ b ↔ ∃ c u, (done i c = true ∧ hit c u) ∧ bit c u ≤ b) :
    runningMin 3 entry n ≤ b ↔ ∃ c u, hit c u ∧ bit c u ≤ b := by
  rw [h.collect enough 3 step,or_iff_right (by omega)]

end MSSC.Edition2.Rounds
