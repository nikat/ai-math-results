import SerialTag32.Command

/-!
# A periodic compiler for arbitrary selections on eleven banks

One packet has room to the left of its command for all preparation pulses
and a full trailing gap. Its test bit chooses between an unconditional
reset and an inactive tick that tests the parity left by the command.
-/
namespace SerialTag32
namespace Packet
open Signal

def addresses : List Nat := [2097152,524288,131072,32768,8192,2048,512,128,32,8,2]

def Valid (bs : Banks) : Prop :=
  Fits 8388608 bs ∧ ∀ d v, (d,v) ∈ bs → d ∈ addresses

theorem bounds : ∀ d ∈ addresses, 2 ≤ d ∧ d ≤ 2097152 := by decide
theorem no_neighbor : ∀ d ∈ addresses, d-1 ∉ addresses := by decide
set_option maxRecDepth 4000 in
theorem no_sum : ∀ a ∈ addresses, ∀ b ∈ addresses, a+b ∉ addresses := by decide

theorem power {d : Nat} (h : d ∈ addresses) : ∃ j : Nat, d = 2^j := by
  simp [addresses] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨21, rfl⟩
  · exact ⟨19, rfl⟩
  · exact ⟨17, rfl⟩
  · exact ⟨15, rfl⟩
  · exact ⟨13, rfl⟩
  · exact ⟨11, rfl⟩
  · exact ⟨9, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨1, rfl⟩

theorem more {n n' : Nat} {bs : Banks} (h : Fits n bs) (e : n ≤ n') : Fits n' bs := by
  cases bs with
  | nil => trivial
  | cons hd bs =>
    obtain ⟨d,v⟩ := hd
    rw [Fits] at h
    exact ⟨by omega,h.2⟩

theorem valid_apply {bs : Banks} (h : Valid bs) (m : Mask) (p q : Bool) :
    Valid (applyMask m p q bs) := by
  refine ⟨h.1.applyMask m p q, ?_⟩
  have ok := h.2
  clear h
  induction bs generalizing p with
  | nil => simp [applyMask]
  | cons hd bs ih =>
    obtain ⟨a,v⟩ := hd
    intro d w e
    rw [applyMask, List.mem_cons] at e
    rcases e with e|e
    · have eq := congrArg Prod.fst e
      change d = a at eq
      exact eq.symm ▸ ok a v (by simp)
    · exact ih _ (fun i u h => ok i u (by simp [h])) d w e

structure Cmd where
  mask : Mask
  test : Bool

abbrev width : Nat := 8388608
abbrev center : Nat := 4194304

def bit (c : Cmd) (i : Nat) : Bool :=
  if i = center then true
  else if i = center+1 then !c.test
  else if center-i ∈ addresses then c.mask (center-i) else false

abbrev Plan := Nat → Cmd
def row (k : Nat) (code : Plan) (j : Nat) := code (j % 2^k)
def wave (k : Nat) (code : Plan) : Stream :=
  fun t => bit (row k code (t / width)) (t % width)

theorem periodic (k : Nat) (code : Plan) : Periodic (2^(23+k)) (wave k code) := by
  intro t
  rw [Nat.pow_add, show 2^23 = width by decide]
  simp only [wave, row, Nat.add_mul_div_left _ _ (by decide : 0 < width),
    Nat.add_mul_mod_self_left, Nat.add_mod_right]

theorem at_time (k : Nat) (code : Plan) (j i : Nat) (hi : i < width) :
    wave k code (width*j + i) = bit (row k code j) i := by
  simp [wave, Nat.mul_add_div (by decide : 0 < width), Nat.div_eq_of_lt hi,
    Nat.mod_eq_of_lt hi]

theorem center_high (c : Cmd) : bit c center = true := by simp [bit]
theorem next_bit (c : Cmd) : bit c (center+1) = !c.test := by
  simp [bit, center]

theorem addressed (c : Cmd) (d : Nat) (h : d ∈ addresses) :
    bit c (center-d) = c.mask d := by
  have b := bounds d h
  unfold bit center
  rw [show 4194304 - (4194304 - d) = d by omega]
  simp [show 4194304 - d ≠ 4194304 by omega,
    show 4194304 - d ≠ 4194304+1 by omega, h]

/-- Preparation and reset pulses never activate a bank. -/
theorem isolated (c : Cmd) (i : Nat) (hi : i ≠ center) (a : bit c i = true)
    (d : Nat) (hd : d ∈ addresses) : d ≤ i ∧ bit c (i-d) = false := by
  have b := bounds d hd
  have h : i = center+1 ∨ center-i ∈ addresses := by
    by_cases h1 : i = center+1
    · exact .inl h1
    · exact .inr (by apply Classical.byContradiction; intro hh; simp [bit, hi, h1, hh] at a)
  rcases h with eq|mem
  · subst i
    have eq : center-(center+1-d) = d-1 := by unfold center; omega
    refine ⟨by unfold center; omega, ?_⟩
    unfold bit
    rw [eq]
    simp [no_neighbor d hd, show center+1-d ≠ center by unfold center; omega,
      show center+1-d ≠ center+1 by unfold center; omega]
  · have b' := bounds _ mem
    have eq : center-(i-d) = (center-i)+d := by unfold center at *; omega
    refine ⟨by unfold center at *; omega, ?_⟩
    unfold bit
    rw [eq]
    simp [no_sum _ mem d hd, show i-d ≠ center by unfold center at *; omega,
      show i-d ≠ center+1 by unfold center at *; omega]

end Packet
end SerialTag32
