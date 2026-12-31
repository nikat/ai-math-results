import MSSC.FlowRound

/-!
A single fixed counting program supplies all digit passes, including
the last pass. The iteration and initialization costs increase the
polynomial degrees, keeping the same sublinear exponent loss.
-/
namespace MSSC.RAM.Flow.Refine

def Worker (c : Cmd) (d w : Nat) (e : Nat → Nat) : Prop :=
  ∀ n β : Nat, 0 < n → 0 < β → ∀ f g : Table n, Bounded β f → Bounded β g →
    Step c ((n+β+2)^d * 2^(1484513816*n/1000000000 + e n))
      ((n+β+2)^d * 2^(1371616630*n/1000000000 + e n)) ((n+β+2)^w) β f g

variable {c : Cmd} {d w : Nat} {e : Nat → Nat}

theorem body_of_worker (worker : Worker c d w e) :
    Copy.Body (rounds c) (d+15) (w+4) e := by
  intro n β hn hb f g hf hg m arr
  have step := worker n β hn hb f g hf hg
  obtain ⟨high,space⟩ := Nat.max_le.mp (high_allowance n β d
    (show n ≤ 1371616630*n/1000000000 + e n by omega))
  obtain ⟨bits,width⟩ := Nat.max_le.mp (width_allowance n β w)
  have time := iteration_allowance n β d (show n ≤ 1484513816*n/1000000000 + e n by omega)
  obtain ⟨t,l,le,ev,out⟩ := rounds_eval (step.mono (Nat.le_refl _) space width)
    hf hg arr high bits
  exact ⟨t,l,ev,out,Nat.le_trans le time⟩

theorem positive_of_worker (he : Schedule.Sublinear e) (worker : Worker c d w e) :
    PositiveCore :=
  Copy.positive_of_body he (body_of_worker worker)

theorem backend_of_worker (he : Schedule.Sublinear e) (worker : Worker c d w e) :
    MixedBackend :=
  Copy.backend_of_body he (body_of_worker worker)

theorem main_of_worker (he : Schedule.Sublinear e) (worker : Worker c d w e) :
    MainClaim :=
  Copy.main_of_body he (body_of_worker worker)

end MSSC.RAM.Flow.Refine
