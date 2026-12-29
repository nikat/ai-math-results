import ClockSpectra.TerminalOne

/-! Disconnected productions with a designated eraser. -/
namespace ClockSpectra.Terminal
open Profile
variable {P : Rules} {i j : Fin 3} {ν a : Bool} {w : L}

theorem simple_atom (h : Realizes P w (atom ν a)) : Simple P true w := by
  intro x
  apply atomic_of (a := ν && a)
  have he : shift (atom ν a) = atom true (ν && a) := by
    funext k; cases k <;> rfl
  rw [← he]
  exact realizes_step h x

theorem together (he : P 2 = []) (c : ∀ u, u = i ∨ u = j ∨ u = 2)
    (ht : Realizes P (P i) (atom ν true)) (hs : Realizes P (P j) (atom ν a)) :
    Settled P (line ν) 9 := by
  apply uniform_line he (Short.ofGen ht)
  intro k
  rcases c k with e|e|e
  · rw [e]; exact atomic_of ht
  · rw [e]; exact atomic_of hs
  · rw [e,he]; exact atomic_nil _ _

theorem mixedPair (he : P 2 = []) (c : ∀ u, u = i ∨ u = j ∨ u = 2)
    (ht : Realizes P (P i) (atom true true)) (hs : Realizes P (P j) (atom false true)) :
    Settled P .VI 9 := by
  have hr : Realizes P (P j) (prepend true (atom true false)) := by
    rw [atom_false]
    exact hs
  apply planeCase he (Short.ofGen ht) (Short.ofGen hr) (by decide) (by decide)
  apply simple_up
  intro k
  rcases c k with e|e|e
  · rw [e]; exact simple_atom ht
  · rw [e]; exact simple_atom hs
  · rw [e,he]; exact fun _ => atomic_nil _ _

def disconnected (P : Rules) : Label :=
  match status (P 0) 0, status (P 1) 1 with
  | .dead, _ => deleted P 0
  | _, .dead => deleted P 1
  | .turn, _ => oneClass P 1
  | _, .turn => oneClass P 0
  | .silent,.silent => .II
  | .flip ν,.silent | .silent,.flip ν => line ν
  | .flip ν,.flip μ => if ν = μ then line ν else .VI

theorem disconnected_correct (he : P 2 = []) (h1 : 0 ∉ P 1) (h0 : 1 ∉ P 0) :
    Settled P (disconnected P) 9 := by
  have hall : Only 1 (P 1) := fun i hi => by
    have : i ≠ 0 := fun e => h1 (e ▸ hi)
    omega
  have hnone : Only 0 (P 0) := fun i hi => by
    have : i ≠ 1 := fun e => h0 (e ▸ hi)
    omega
  have hA := status_correct he hnone
  have hB := status_correct he hall
  have h01 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have h10 : ∀ i : Fin 3, i = 1 ∨ i = 0 ∨ i = 2 := by decide
  have full (ha : Realizes P (P 0) zero) (hb : Realizes P (P 1) zero) :
      Settled P .II 9 := by
    have upper (i) : parity (P i) = false := by
      rcases h01 i with rfl|rfl|rfl
      · exact ha.2 []
      · exact hb.2 []
      · rw [he]; rfl
    apply nullCase he
    rintro m ⟨u,hu⟩
    have hx := (parity_character P).ext_sweep (zero_character P) upper false (double u)
    rw [sweep_double] at hx
    exact (hu.2 []).symm.trans hx
  have hleft : (P 0).count 0 = 1 → Settled P (oneClass P 1) 9 :=
    single_correct he h1
  have hright : (P 1).count 1 = 1 → Settled P (oneClass P 0) 9 :=
    fun hc => one_correct ⟨he,h10,h0,by rw [hc]⟩ hnone
  unfold disconnected
  cases ha : status (P 0) 0 <;> rw [ha] at hA
  · exact deleted_case he hA
  · cases hb : status (P 1) 1 <;> rw [hb] at hB
    · exact deleted_case he hB
    · exact full hA hB
    · exact hright hB.2
    · rename_i ν
      exact together he h10 hB (a := false) (by rw [atom_false]; exact hA)
  · cases hb : status (P 1) 1 <;> rw [hb] at hB
    · exact deleted_case he hB
    all_goals exact hleft hA.2
  · rename_i ν
    cases hb : status (P 1) 1 <;> rw [hb] at hB
    · exact deleted_case he hB
    · exact together he h01 hA (a := false) (by rw [atom_false]; exact hB)
    · exact hright hB.2
    · rename_i μ
      cases ν <;> cases μ
      · exact together he h01 hA hB
      · exact mixedPair he h10 hB hA
      · exact mixedPair he h01 hA hB
      · exact together he h01 hA hB

/-- The only remaining triangular source count is two. -/
def triangular (P : Rules) : Option Label :=
  if 1 ∉ P 0 then some (disconnected P)
  else if 0 ∉ P 0 then some (classify P)
  else if (P 0).count 0 = 1 then some (oneClass P 1)
  else if (P 0).count 0 > 2 ∨ 2 ≤ (P 1).count 1 then some (deleted P 0)
  else none

theorem triangular_sound (he : P 2 = []) (h1 : 0 ∉ P 1)
    {c : Label} (h : triangular P = some c) : Settled P c 9 := by
  unfold triangular at h
  split at h
  next h0 => cases h; exact disconnected_correct he h1 h0
  next hdep =>
    split at h
    next h0 => cases h; exact classify_correct he h1 h0
    next hz =>
      split at h
      next h0 => cases h; exact single_correct he h1 h0
      next hone =>
        split at h
        next h0 =>
          cases h
          apply deleted_case he
          rcases h0 with h0|h0
          · exact fun hb => Nat.not_lt_of_le (Prune.diagonal_le hb) h0
          · have hp := List.count_pos_iff.mpr (Classical.byContradiction hz)
            exact Prune.critical_edge (by decide : (0 : Fin 3) ≠ 1) (by omega) h0
              (Classical.byContradiction hdep)
        next => contradiction

theorem triangular_critical (h : triangular P = none) :
    1 ∈ P 0 ∧ (P 0).count 0 = 2 ∧ (P 1).count 1 ≤ 1 := by
  have hh := List.count_pos_iff (a := 0) (l := P 0)
  unfold triangular at h
  split at h
  · contradiction
  next h0 =>
    split at h
    · contradiction
    next h1 =>
      split at h
      · contradiction
      next h2 =>
        split at h
        · contradiction
        · exact ⟨Classical.byContradiction h0,by have := hh.mpr (Classical.byContradiction h1); omega⟩

theorem triangular_remaining (h : triangular P = none) :
    1 ∈ P 0 ∧ (P 0).count 0 = 2 :=
  ⟨(triangular_critical h).1,(triangular_critical h).2.1⟩

end ClockSpectra.Terminal
