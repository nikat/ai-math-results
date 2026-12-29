import HeapBounds.SmallPacked

/-! Each row is replayed with one integer sum per observation.
The entry bound and total stake keep the sum in its own lane. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll.Small
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option Elab.async false

def dot (f : ℕ → ℕ) : Row → ℕ
  | [] => 0
  | (j,w) :: t => w*f j + dot f t

def size : Row → ℕ := dot (fun _ => 1)

def bound : ℕ := 2^55

theorem size_lt : 35280 * bound < span := by decide
theorem span_pos : 0 < span := by decide

theorem dot_le {r : Row} {f : ℕ → ℕ} (h : ∀ p ∈ r, f p.1 ≤ bound) :
    dot f r ≤ size r * bound := by
  induction r with
  | nil => simp [dot,size]
  | cons p t ih =>
    obtain ⟨j,w⟩ := p
    have e : f j ≤ bound := h (j,w) List.mem_cons_self
    have b := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [size,dot,mul_one,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left w e) b

theorem distribute (r : Row) (f : ℕ → ℕ) :
    dot f r = dot (fun j => f j % span) r + span * dot (fun j => f j / span) r := by
  induction r with
  | nil => simp [dot]
  | cons p t ih =>
    rcases p with ⟨j,w⟩
    simp only [dot]
    rw [ih]
    calc
      _ = w * (f j % span + span * (f j / span)) +
          (dot (fun i => f i % span) t + span * dot (fun i => f i / span) t) :=
        by rw [Nat.mod_add_div]
      _ = _ := by ring

theorem digit_succ (x i : ℕ) : digit x (i+1) = digit (x/span) i := by
  rw [digit,digit,Nat.div_div_eq_div_mul,pow_succ']

theorem digit_mod (x i : ℕ) (hi : i < 8) : digit (x % span^8) i = digit x i := by
  have hd : span^(i+1) ∣ span^8 := pow_dvd_pow _ hi
  rw [digit,digit,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,
      ← pow_succ,Nat.mod_mod_of_dvd _ hd]

theorem dot_digit (r : Row) (f : ℕ → ℕ) (i : ℕ) (hs : size r ≤ 35280)
    (h : ∀ p ∈ r, ∀ k ≤ i, digit (f p.1) k ≤ bound) :
    digit (dot f r) i = dot (fun j => digit (f j) i) r := by
  induction i generalizing f with
  | zero =>
    have h₀ : dot (fun j => f j % span) r < span := by
      refine lt_of_le_of_lt ((dot_le ?_).trans (Nat.mul_le_mul_right _ hs)) size_lt
      intro p hp
      simpa [digit] using h p hp 0 le_rfl
    simp only [digit,pow_zero,Nat.div_one]
    rw [distribute r f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h₀]
  | succ i ih =>
    have h₀ : dot (fun j => f j % span) r < span := by
      refine lt_of_le_of_lt ((dot_le ?_).trans (Nat.mul_le_mul_right _ hs)) size_lt
      intro p hp
      simpa [digit] using h p hp 0 (Nat.zero_le _)
    simp only [digit_succ]
    rw [distribute r f,Nat.add_mul_div_left _ _ span_pos,Nat.div_eq_of_lt h₀,zero_add]
    apply ih
    intro p hp k hk
    rw [← digit_succ]
    exact h p hp _ (Nat.succ_le_succ hk)

end
end HeapBounds.Truncation.Concrete.Count.Roll.Small
