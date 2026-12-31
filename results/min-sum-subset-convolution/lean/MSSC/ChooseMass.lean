import Std

/-! Binary words with a prescribed number of set bits. After a branch
the new count can be obtained by one multiplication and an exact
division, including at the boundary quotas. -/
namespace MSSC.Covering.Quota

def ways : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 1
  | r+1,h+1 => ways r (h+1) + ways r h

@[simp] theorem ways_nil (r : Nat) : ways r 0 = 1 := by
  cases r <;> rfl

theorem ways_succ (r h : Nat) : ways (r+1) (h+1) = ways r (h+1) + ways r h := rfl

theorem ways_pos (r h : Nat) : 0 < ways r h ↔ h ≤ r := by
  induction r generalizing h with
  | zero =>
    cases h with
    | zero => exact ⟨fun _ => Nat.zero_le _,fun _ => Nat.succ_pos _⟩
    | succ h => exact ⟨fun pos => (Nat.lt_irrefl 0 pos).elim,
        fun le => (Nat.not_lt_zero h le).elim⟩
  | succ r ih =>
    cases h with
    | zero => exact ⟨fun _ => Nat.zero_le _,fun _ => Nat.succ_pos _⟩
    | succ h =>
      constructor
      · intro pos
        by_cases le : h ≤ r
        · exact Nat.succ_le_succ le
        · have a := Nat.eq_zero_of_not_pos (mt (ih h).mp le)
          have b := Nat.eq_zero_of_not_pos (mt (ih (h+1)).mp (fun t => le (Nat.le_of_succ_le t)))
          rw [ways_succ,b,a] at pos
          exact (Nat.lt_irrefl 0 pos).elim
      · intro le
        exact Nat.lt_of_lt_of_le ((ih h).mpr (Nat.le_of_succ_le_succ le)) (Nat.le_add_left ..)

theorem ways_zero (r h : Nat) : ways r h = 0 ↔ r < h := by
  constructor
  · intro eq
    apply Nat.lt_of_not_le
    intro le
    have hpos := (ways_pos r h).mpr le
    rw [eq] at hpos
    exact Nat.lt_irrefl 0 hpos
  · exact fun lt => Nat.eq_zero_of_not_pos (mt (ways_pos r h).mp (Nat.not_le.mpr lt))

theorem ways_le (r h : Nat) : ways r h ≤ 2^r := by
  induction r generalizing h with
  | zero =>
    cases h with
    | zero => exact Nat.le_refl 1
    | succ h => exact Nat.zero_le _
  | succ r ih =>
    cases h with
    | zero => exact Nat.two_pow_pos _
    | succ h =>
      rw [ways_succ,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add (ih _) (ih _)

theorem take_mul_succ (r h : Nat) :
    ways (r+1) (h+1) * (h+1) = ways r h * (r+1) := by
  induction r generalizing h with
  | zero => cases h <;> simp [ways]
  | succ r ih =>
    have split : ways r h * (r+1) + ways (r+1) h * h = ways (r+1) h * (r+1) := by
      cases h with
      | zero => simp
      | succ h =>
        rw [ih h,ways_succ r h,Nat.add_mul]
    rw [ways_succ (r+1) h,Nat.add_mul,ih h,Nat.mul_succ (ways (r+1) h) h,
      ←Nat.add_assoc,split,Nat.mul_succ (ways (r+1) h) (r+1)]

theorem take_mul (r h : Nat) (pos : 0 < h) :
    ways (r+1) h * h = ways r (h-1) * (r+1) := by
  cases h with
  | zero => contradiction
  | succ h => exact take_mul_succ r h

theorem skip_mul (r h : Nat) :
    ways (r+1) h * (r+1-h) = ways r h * (r+1) := by
  cases h with
  | zero => simp
  | succ h =>
    rw [Nat.mul_sub,take_mul_succ r h,ways_succ r h,Nat.add_mul,
      Nat.add_sub_cancel]

theorem skip_div (r h : Nat) :
    ways (r+1) h * (r+1-h) / (r+1) = ways r h := by
  rw [skip_mul,Nat.mul_div_cancel _ (Nat.succ_pos _)]

theorem take_div (r h : Nat) (pos : 0 < h) :
    ways (r+1) h * h / (r+1) = ways r (h-1) := by
  rw [take_mul r h pos,Nat.mul_div_cancel _ (Nat.succ_pos _)]

theorem take_div_succ (r h : Nat) :
    ways (r+1) (h+1) * (h+1) / (r+1) = ways r h :=
  take_div r (h+1) (Nat.succ_pos _)

end MSSC.Covering.Quota
