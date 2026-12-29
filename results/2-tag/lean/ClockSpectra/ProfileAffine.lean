import ClockSpectra.ProfileCheck
import ClockSpectra.Delay

/-! Difference and inverse-difference exclusions, at arbitrary rule lengths. -/
namespace ClockSpectra.Profile

def affine (g : Pair) : Bool :=
  [false,true].any fun e => [false,true].any fun b =>
    [false,true].all fun i => [false,true].all fun x =>
      [false,true].any fun j =>
        decide (child g x [i] = [j]) &&
        ((g.get j).root == (x ^^ (e && (g.get i).root) ^^ b))

theorem affine_sound {g : Pair} (h : affine g = true) : Resolved g .II 9 := by
  intro P he hg
  subst g
  obtain ⟨e,_,h⟩ := List.any_eq_true.mp h
  obtain ⟨b,_,h⟩ := List.any_eq_true.mp h
  have mem : ∀ i : Bool, i ∈ [false,true] := by decide
  let tok := fun i => P (idx i)
  have step (i x : Bool) : ∃ j, sweep P x (tok i) = tok j ∧
      parity (tok j) = (x ^^ (e && parity (tok i)) ^^ b) := by
    obtain ⟨j,_,hj⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp h i (mem i)) x (mem x))
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hj
    have eq (u) : expand P [u] = tok u := List.append_nil _
    have hc := child_correct he x [i]
    rw [eq,of_decide_eq_true h₁,eq] at hc
    rw [proj,proj] at h₂
    exact ⟨j,hc,beq_iff_eq.mp h₂⟩
  have law (p : Mask) (n : Nat) (i : Bool) :
      flipAt P (tok i) p (n+1) = (p n ^^ (e && flipAt P (tok i) p n) ^^ b) := by
    induction n generalizing i p with
    | zero =>
      obtain ⟨j,hj,hk⟩ := step i (p 0)
      simpa [flipAt,run_history,hj,show ∀ q, history q 0 = [] from fun _ => rfl,run] using hk
    | succ n ih =>
      obtain ⟨j,hj,_⟩ := step i (p 0)
      simp only [flipAt,run_history,hj]
      simpa only [flipAt,run_history,shift] using ih (shift p) j
  have lin (i) : Linear P (tok i) (!e) 1 :=
    Linear.of_flip_update e (fun _ => b) (fun p n => law p n i)
  refine Settled.weaken (noSuffix he ?_) (Nat.zero_le _)
  intro m n hm
  obtain ⟨w,hw⟩ := expand_exists he ⟨n,hm⟩
  have z := Linear.tokens_zero (block := tok) (weight := fun _ => 1) lin (indices := w) hw.2
  cases w with
  | nil =>
    funext i
    have h0 := hw.2 (List.replicate i false)
    simpa [expand,zero] using h0.symm
  | cons i w => exact False.elim (Nat.one_ne_zero (z i (by simp)))

end ClockSpectra.Profile
