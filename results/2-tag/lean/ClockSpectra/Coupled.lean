import ClockSpectra.CoupledCheck
import ClockSpectra.PruneOdd
import ClockSpectra.Reorder

/-! Complete decision for coupled erasing tables and the uniform nine-token bound. -/
namespace ClockSpectra.Profile

def shapeOf (P : Rules) :=
  ((P 0).count 0,(P 0).count 1,(P 1).count 0,(P 1).count 1)

def coupled (P : Rules) : Label :=
  match check (profile P) with
  | some c => c
  | none => (check (profile (flip P))).getD .II

theorem coupled_correct (P : Rules) (he : P 2 = []) (hx : 1 ∈ P 0) (hy : 0 ∈ P 1) :
    Settled P (coupled P) 9 := by
  unfold coupled
  cases h : check (profile P) with
  | some c => exact check_sound h P he rfl
  | none =>
    cases h' : check (profile (flip P)) with
    | some c =>
      exact exchange_settled (i := 0) (j := 1) (check_sound h' (flip P) (flip_erases he) rfl)
    | none =>
      apply Settled.weaken _ (Nat.zero_le 9)
      apply noSuffix he
      by_cases ha : Bounded P [0]
      · have ht : shapeOf P ∉ shapes := by
          intro ht
          have e := check_complete P ht
          simp [h] at e
        have hu : ((P 1).count 1,(P 1).count 0,(P 0).count 1,(P 0).count 0) ∉ shapes := by
          intro hu
          have e : shapeOf (flip P) ∈ shapes := by
            simp only [shapeOf,flip,count_exchange]
            exact hu
          have e' := check_complete (flip P) e
          simp [h'] at e'
        have hr := Prune.coupled_shape (by decide : (0 : Fin 3) ≠ 1) ha hx hy
        unfold Prune.shape at hr
        split at hr
        · rcases hr with e|e
          · exact False.elim (ht (List.mem_cons_of_mem _ e))
          · exact False.elim (hu (List.mem_cons_of_mem _ e))
        · rcases hr with e|e|e
          · exact fun _ _ => Cost.parity_case P (Prune.odd_obstructed P he e)
          · exact False.elim (ht (List.mem_cons.mpr (.inl e)))
          · exact False.elim (hu (List.mem_cons.mpr (.inl e)))
      · exact fun _ _ => Prune.unbounded_coupled P he hx hy ha

theorem coupled_cost {P : Rules} (he : P 2 = []) (hx : 1 ∈ P 0) (hy : 0 ∈ P 1)
    {m : Mask} (h : spectrum P m) : ∃ k, k ≤ 19 ∧ ProgramLength P m k := by
  have hs := coupled_correct P he hx hy
  exact hs.2 m ((hs.1 m).mp h)

end ClockSpectra.Profile
