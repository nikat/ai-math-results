import MSSC.HybridRun
import MSSC.PackSlope

/-! The two outer branches use the ordinary input tape, including the
signed header and arrays. The middle branch is isolated as a counting
pass on the refined arrays, with a limit on every visited address and
every word. -/
namespace MSSC.Edition2
open RAM RAM.Flow RAM.Flow.Hybrid

theorem rate_floor (D : Design) (valid : D ∈ designs) :
    148451400000 ≤ D.timeRate ∧ 124225700000 ≤ D.spaceRate := by
  simp only [designs,List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem rate_access (D : Design) (valid : D ∈ designs) (n : Nat) :
    1484514*n/1000000 ≤ D.timeRate*n/rateUnit ∧
    1242257*n/1000000 ≤ D.spaceRate*n/rateUnit := by
  obtain ⟨t,s⟩ := rate_floor D valid
  have tt := Nat.mul_le_mul_right n t
  have ss := Nat.mul_le_mul_right n s
  unfold rateUnit
  omega

private theorem narrow_space (n β : Nat) :
    256*2^n * Hybrid.smallWidth n β ≤ (n+β+2)^80 * 2^(n+β) := by
  let P := n+β+2
  have two : 2 ≤ P := by unfold P; omega
  have head : n+β+30 ≤ P^12 := by
    rw [Nat.pow_succ P 11]
    have scale := Nat.mul_le_mul_right P
      (Nat.le_trans (by decide : 15 ≤ 2^11) (Nat.pow_le_pow_left two 11))
    unfold P at *
    omega
  have words : max (n+β+30) (Radix.words n β) ≤ P^12*2^β :=
    Nat.max_le.mpr ⟨Nat.le_trans head (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)),
      Radix.word_cap n β⟩
  exact (Radix.run_rates n β _ _ (Radix.pass_time n β) words).2

variable {n β D d w e : Nat} {c : Cmd} {f g : Table n}

private theorem direct_steps {a : Nat} (rate : n ≤ a) (wide : 2^n ≤ (n+β+2)^D) :
    Walk.walkBound n ≤ (n+β+2)^(d+D+12)*2^a := by
  have fits : 3^n ≤ (n+β+2)^(d+D)*2^a := by
    calc
      _ ≤ (2*2)^n := Nat.pow_le_pow_left (by decide) _
      _ ≤ (n+β+2)^(d+D)*2^a := by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul (Nat.le_trans wide (Nat.pow_le_pow_right (by omega) (by omega)))
          (Nat.pow_le_pow_right (by decide) rate)
  exact Nat.le_trans (Nat.le_add_right _ 4) (Walk.walk_allowance n β (d+D) 0 rate (.inr fits))

def PassAt (B : Design) (d w e : Nat) (c : Cmd) (β : Nat) (f g : Table n) :=
  Scale.Pass c ((n+β+2)^d*2^(B.timeRate*n/rateUnit + e))
    ((n+β+2)^d*2^(B.spaceRate*n/rateUnit + e)) ((n+β+2)^w) β f g

theorem run_of_middle (B : Design) (valid : B ∈ designs) (hf : Bounded β f)
    (hg : Bounded β g)
    (middle : Hybrid.Gap D n β → PassAt B d w e c β f g) :
    ∃ l, let t := run (Walk.program (code D c)) (initial n β f g) l
         t.halted = true ∧ Convolution f g (output n t) ∧
           t.elapsed ≤ (n+β+2)^degree d w D * 2^(B.timeRate*n/rateUnit + e) ∧
           space t ≤ (n+β+2)^degree d w D * 2^(B.spaceRate*n/rateUnit + e) := by
  obtain ⟨ht,hs⟩ := rate_access B valid n
  by_cases small : 1000000*β ≤ 242257*n
  · obtain ⟨l,le,halt,out,time,_,_,mem⟩ := Walk.run_pass (small_pass D c small)
      hf hg (Nat.le_refl _) (Nat.le_max_left ..)
    have ta := (Hybrid.small_rates n β small).1
    have sa := narrow_space n β
    have grow {u v i : Nat} (h : u ≤ v) (hi : i ≤ 81) :
        (n+β+2)^i*2^u ≤ (n+β+2)^degree d w D * 2^(v+e) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by unfold degree; omega))
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨l,halt,out,Nat.le_trans time (Nat.le_trans (Nat.mul_le_mul_right _ le)
      (Nat.le_trans ta (grow ht (by decide)))),
      Nat.le_trans mem (Nat.le_trans sa (grow (by omega) (by decide)))⟩
  · let P := n+β+2
    let a := B.timeRate*n/rateUnit + e
    let b := B.spaceRate*n/rateUnit + e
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
        exact Scale.Pass.mono (middle ⟨by omega,h⟩) (Nat.mul_le_mul_right _ pad)
          (Nat.le_trans (Nat.mul_le_mul_right _ pad) (Nat.le_max_left ..)) (Nat.le_max_left ..)
      · exact direct_steps ha
    have bits : n+4*β+14 ≤ U := Nat.le_trans (by omega) (Nat.le_max_right ..)
    obtain ⟨l,le,halt,out,time,_,_,mem⟩ := Walk.run_pass pass hf hg (Nat.le_max_right ..) bits
    obtain ⟨ta,sa⟩ := wide_rates n β T H W (d+D+12) w D a b ha hb
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    exact ⟨l,halt,out,Nat.le_trans time (Nat.le_trans (Nat.mul_le_mul_right _ le) ta),
      Nat.le_trans mem sa⟩

end MSSC.Edition2
