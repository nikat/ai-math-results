import MSSC.HybridPass
import MSSC.HybridRates

/-! The guard tests are executed on the same fixed program for every
input. Middle-width instances alone require a separate counting pass. -/
namespace MSSC.RAM.Flow.Hybrid

def Gap (D n β : Nat) : Prop :=
  242257*n < 1000000*β ∧ (n+β+2)^D < 2^n

def degree (d w D : Nat) := d+D+12+2*w+4*D+100

variable {n β D d w e : Nat} {c : Cmd} {f g : Table n}

private theorem direct_budget {a : Nat} (rate : n ≤ a) (wide : 2^n ≤ (n+β+2)^D) :
    Walk.walkBound n ≤ (n+β+2)^(d+D+12)*2^a := by
  have fits : 3^n ≤ (n+β+2)^(d+D)*2^a := by
    calc
      _ ≤ (2*2)^n := Nat.pow_le_pow_left (by decide) _
      _ ≤ (n+β+2)^(d+D)*2^a := by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul (Nat.le_trans wide (Nat.pow_le_pow_right (by omega) (by omega)))
          (Nat.pow_le_pow_right (by decide) rate)
  exact Nat.le_trans (Nat.le_add_right _ 4) (Walk.walk_allowance n β (d+D) 0 rate (.inr fits))

theorem run_of_gap (hf : Bounded β f) (hg : Bounded β g)
    (middle : Gap D n β → Scale.Pass c
      ((n+β+2)^d*2^(1484514*n/1000000 + e))
      ((n+β+2)^d*2^(1371800*n/1000000 + e)) ((n+β+2)^w) β f g) :
    ∃ l, let t := run (Walk.program (code D c)) (initial n β f g) l
         t.halted = true ∧ Convolution f g (output n t) ∧
           t.elapsed ≤ (n+β+2)^degree d w D * 2^(1484514*n/1000000 + e) ∧
           space t ≤ (n+β+2)^degree d w D * 2^(1371800*n/1000000 + e) := by
  by_cases small : 1000000*β ≤ 242257*n
  · obtain ⟨l,le,halt,out,time,_,_,mem⟩ := Walk.run_pass (small_pass D c small)
      hf hg (Nat.le_refl _) (Nat.le_max_left ..)
    obtain ⟨ta,sa⟩ := small_rates n β small
    have grow (v : Nat) : (n+β+2)^81*2^v ≤ (n+β+2)^degree d w D * 2^(v+e) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by unfold degree; omega))
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨l,halt,out,Nat.le_trans time (Nat.le_trans (Nat.mul_le_mul_right _ le)
      (Nat.le_trans ta (grow _))),Nat.le_trans mem (Nat.le_trans sa (grow _))⟩
  · let P := n+β+2
    let a := 1484514*n/1000000 + e
    let b := 1371800*n/1000000 + e
    have ha : n ≤ a := by unfold a; omega
    have hb : n ≤ b := by unfold b; omega
    let T := P^(d+D+12)*2^a
    let H := P^(d+D+12)*2^b
    let W := P^w
    let U := max W (2*n+4*β+30+P^D)
    have pass : Scale.Pass (code D c) (T+4*n+D+36) (max H (256*2^n)) U β f g := by
      apply large_pass (Nat.le_max_right ..) (Nat.le_max_right ..) (by omega)
      · intro h
        have pad : P^d ≤ P^(d+D+12) := Nat.pow_le_pow_right (by unfold P; omega) (by omega)
        exact (middle ⟨by omega,h⟩).mono (Nat.mul_le_mul_right _ pad)
          (Nat.le_trans (Nat.mul_le_mul_right _ pad) (Nat.le_max_left ..)) (Nat.le_max_left ..)
      · exact direct_budget ha
    have bits : n+4*β+14 ≤ U := Nat.le_trans (by omega) (Nat.le_max_right ..)
    obtain ⟨l,le,halt,out,time,_,_,mem⟩ := Walk.run_pass pass hf hg (Nat.le_max_right ..) bits
    obtain ⟨ta,sa⟩ := wide_rates n β T H W (d+D+12) w D a b ha hb
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    exact ⟨l,halt,out,Nat.le_trans time (Nat.le_trans (Nat.mul_le_mul_right _ le) ta),
      Nat.le_trans mem sa⟩

end MSSC.RAM.Flow.Hybrid
