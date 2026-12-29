import ClockSpectra.Powers

/-!
# Dyadic masks and finite sets of lit sites

For d a power of two, the d-fold difference at j+d is the XOR of
the bits at j+d and j. Thus eventual period d is equivalent to finite
support after d differences. Removing the last nonzero coefficient
expresses any finitely supported stream in the nonnegative powers of
the difference operator. Shifting all exponents back gives the sites.
-/

namespace ClockSpectra.Four

theorem dyadic_prepend (a : Bool) (m : Mask) :
    Dyadic (prepend a m) ↔ Dyadic m := by
  constructor
  · rintro ⟨r,N,h⟩
    refine ⟨r,N,fun j hj => ?_⟩
    have e := h (j+1) (by omega)
    rw [Nat.add_right_comm j 1,prepend,prepend] at e
    exact e
  · rintro ⟨r,N,h⟩
    refine ⟨r,N+1,?_⟩
    rintro (_|j) hj
    · omega
    · rw [Nat.add_right_comm j 1,prepend,prepend]
      exact h j (by omega)

/-- The delay identity (1 + Z)^(2^r) = 1 + Z^(2^r) above the initial boundary. -/
theorem dyadic_difference (r : Nat) (m : Mask) (j : Nat) :
    iterate (2^r) m (j + 2^r) = (m (j + 2^r) ^^ m j) := by
  induction r generalizing m j with
  | zero => rfl
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_two, iterate_add, ← Nat.add_assoc]
    calc
      _ = (iterate (2^r) m (j+2^r+2^r) ^^ iterate (2^r) m (j+2^r)) := by
        -- Apply the previous identity to the intermediate stream.
        exact ih (m := iterate (2^r) m) (j + 2^r)
      _ = _ := by
        rw [ih (m := m) (j+2^r), ih (m := m) j]
        exact (by decide : ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c)) _ _ _

/-- Finite support of a suitably differenced stream. -/
theorem dyadic_iff_finite (m : Mask) :
    Dyadic m ↔ ∃ r N : Nat, ∀ j, N ≤ j → iterate (2^r) m j = false := by
  constructor
  · rintro ⟨r,N,h⟩
    refine ⟨r,N+2^r,fun j hj => ?_⟩
    obtain ⟨k,hk,rfl⟩ : ∃ k, N ≤ k ∧ j = k + 2^r := ⟨j-2^r,by omega,by omega⟩
    rw [dyadic_difference,h k hk,Bool.xor_self]
  · rintro ⟨r,N,h⟩
    refine ⟨r,N,fun j hj => ?_⟩
    have e := h (j+2^r) (Nat.le_trans hj (Nat.le_add_right _ _))
    rw [dyadic_difference] at e
    exact (by decide : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ e

/-- Eliminate the highest possible coefficient, keeping the expansion
strictly below the cutoff. This gives distinct nonnegative exponents. -/
theorem finite_expansion (N : Nat) (m : Mask) (h : ∀ j, N ≤ j → m j = false) :
    ∃ xs : List Int, xs.Nodup ∧ (∀ i ∈ xs, 0 ≤ i ∧ i < (N : Int)) ∧ lights xs = m := by
  induction N generalizing m with
  | zero =>
    refine ⟨[],by simp,by simp,?_⟩
    exact (funext (fun j => h j (Nat.zero_le j))).symm
  | succ n ih =>
    cases hn : m n with
    | false =>
      have ht (j) (hj : n ≤ j) : m j = false := by
        rcases Nat.eq_or_lt_of_le hj with rfl | lt
        · exact hn
        · exact h j lt
      obtain ⟨xs,hx,hb,he⟩ := ih m ht
      exact ⟨xs,hx,fun i hi => by have := hb i hi; omega,he⟩
    | true =>
      let v := power (Int.ofNat n) pulse
      have hp : v n = true ∧ ∀ j, n < j → v j = false := iterate_pulse_last n
      have ht (j) (hj : n ≤ j) : add v m j = false := by
        unfold add
        rcases Nat.eq_or_lt_of_le hj with rfl | lt
        · rw [hp.1,hn]; rfl
        · rw [hp.2 j lt,h j lt]; rfl
      obtain ⟨xs,hx,hb,he⟩ := ih (add v m) ht
      refine ⟨(n : Int) :: xs, ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        exact ⟨fun hmem => by have := hb _ hmem; omega,hx⟩
      · rw [List.forall_mem_cons]
        exact ⟨by omega,fun i hi => by have := hb i hi; omega⟩
      · rw [lights,he]
        funext j
        exact (by decide : ∀ a b : Bool, (a ^^ (a ^^ b)) = b) (v j) (m j)

private theorem nonnegative_finite (xs : List Int) (h : ∀ i ∈ xs, 0 ≤ i) :
    ∃ N : Nat, ∀ j, N ≤ j → lights xs j = false := by
  induction xs with
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | cons i xs ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨N,hN⟩ := ih h.2
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h.1
    refine ⟨max (n+1) N,fun j hj => ?_⟩
    change (iterate n pulse j ^^ lights xs j) = false
    rw [(iterate_pulse_last n).2 j (by omega),hN j (by omega)]
    rfl

private theorem left_bound (xs : List Int) : ∀ i ∈ xs, (-i).toNat ≤ left xs := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.forall_mem_cons]
    change _ ≤ max (-i).toNat (left xs) ∧ ∀ j ∈ xs, _ ≤ max (-i).toNat (left xs)
    exact ⟨Nat.le_max_left _ _,fun j hj => Nat.le_trans (ih j hj) (Nat.le_max_right _ _)⟩

/-- A shift by a large enough power of two moves every site into the
nonnegative half-line. Repeated sites, if any, need no special treatment. -/
theorem dyadic_lights (xs : List Int) : Dyadic (lights xs) := by
  let r := left xs
  let k : Nat := 2^r
  have hk : left xs ≤ k := Nat.le_of_lt Nat.lt_two_pow_self
  have shift_nonneg : ∀ i ∈ xs.map (fun x => (k : Int) + x), 0 ≤ i := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    have h := Nat.le_trans (left_bound xs x hx) hk
    omega
  obtain ⟨N,hN⟩ := nonnegative_finite _ shift_nonneg
  apply (dyadic_iff_finite _).mpr
  refine ⟨r,N,?_⟩
  change ∀ j, N ≤ j → power (k : Int) (lights xs) j = false
  rw [power_lights]
  exact hN

/-- A mask has eventually power-of-two period exactly when it is the XOR
sum of a finite set of distinct integer powers of the difference operator
applied to the unit pulse. -/
theorem dyadic_iff (m : Mask) :
    Dyadic m ↔ ∃ xs : List Int, xs.Nodup ∧ lights xs = m := by
  constructor
  · intro h
    obtain ⟨r,N,hN⟩ := (dyadic_iff_finite m).mp h
    let k : Int := (↑(2^r : Nat) : Int)
    obtain ⟨xs,hx,_,he⟩ := finite_expansion N (power k m) hN
    refine ⟨xs.map (fun i => -k+i), ?_, ?_⟩
    · apply hx.map
      intro a b hab
      dsimp
      omega
    · rw [← power_lights, he, ← power_add, show -k+k=0 by omega, power_zero]
  · rintro ⟨xs,_,rfl⟩
    exact dyadic_lights xs

end ClockSpectra.Four
