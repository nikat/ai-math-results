import MSSC.FlowRoute
import MSSC.FlowRoundCore
import MSSC.FlowJoint

/-! Rebuild the two packed arrays before each counting pass. -/
namespace MSSC.RAM.Flow.Scale
open Refine

variable {n β k T H W : Nat} {f g : Table n} {m : Mem} {c : Cmd}

def Pass (c : Cmd) (T H W : Nat) {n : Nat} (β : Nat) (f g : Table n) : Prop :=
  ∀ k, k ≤ β → ∀ m, Scaled β k f g m → ∃ t l,
    l ≤ T ∧ Eval H W c m t l ∧ Counts W β k f g t

theorem Pass.mono {U I V : Nat} (pass : Pass c T H W β f g)
    (time : T ≤ U) (high : H ≤ I) (bits : W ≤ V) : Pass c U I V β f g := by
  intro k hk m data
  obtain ⟨t,l,le,ev,cnt⟩ := pass k hk m data
  exact ⟨t,l,Nat.le_trans le time,ev.mono high bits,cnt.mono bits⟩

theorem step_of_pass (pass : Pass c T H W β f g)
    (hf : Bounded β f) (hg : Bounded β g)
    (high : 256*2^n ≤ H) (bits : n+4*β+14 ≤ W) :
    Step (.seq route c) (routeBound n β + T) H W β f g := by
  intro k hk m curr
  obtain ⟨s,j,le,ev,scaled⟩ := route_eval curr hf hg hk high bits
  obtain ⟨t,l,cost,run,cnt⟩ := pass k hk s scaled
  exact ⟨_,_,Nat.add_le_add le cost,ev.seq run,cnt⟩

/-- Corrected replay sums may use different multiplicities in different
rows. Bounds on the widths of their stored values are still required. -/
theorem counts_of_replay (curr : Current β k f g m) (hk : k ≤ β)
    {R : ReplaySchedule n} (ok : MomentRows β f g R)
    (writes : ∀ i : Index n, ∀ b : Nat, b < 2 →
      m (recordAddr n i.val+1+b) =
        replayCount (R k (fun j => m (recordAddr n j.val))) i (Mixed.tags β f g k i) b)
    (fits : ∀ i : Index n, Data W (m (recordAddr n i.val+1)) ∧
      Data W (m (recordAddr n i.val+2))) : Counts W β k f g m := by
  refine ⟨curr,?_,?_,?_,fits⟩
  · intro i
    rw [writes i 0 (by decide)]
    exact curr.replay_pos hk ok i 0
  · intro i
    change 0 < m (recordAddr n i.val+1+1) ↔ _
    rw [writes i 1 (by decide)]
    exact curr.replay_pos hk ok i 1
  · intro i
    change 0 ≤ m (recordAddr n i.val+1+0) ∧ 0 ≤ m (recordAddr n i.val+1+1)
    rw [writes i 0 (by decide),writes i 1 (by decide)]
    exact ⟨ReplayRow.total_nonneg ..,ReplayRow.total_nonneg ..⟩

theorem worker_of_pass {d w : Nat} {e : Nat → Nat}
    (impl : ∀ n β : Nat, 0 < n → 0 < β → ∀ f g : Table n, Bounded β f → Bounded β g →
      Pass c ((n+β+2)^d * 2^(1484513816*n/1000000000 + e n))
        ((n+β+2)^d * 2^(1371616630*n/1000000000 + e n)) ((n+β+2)^w) β f g) :
    Worker (.seq route c) (d+14) (w+4) e := by
  intro n β hn hb f g hf hg
  obtain ⟨high,space⟩ := Nat.max_le.mp (Copy.input_allowance n β d
    (show n ≤ 1371616630*n/1000000000 + e n by omega)).2
  obtain ⟨bits,width⟩ := Nat.max_le.mp (Copy.input_words n β w)
  have time := (Copy.input_allowance n β d
    (show n ≤ 1484513816*n/1000000000 + e n by omega)).1
  have one := (Copy.input_allowance n β d
    (show n ≤ 1484513816*n/1000000000 + e n by omega)).2
  have grow (a : Nat) : 2*((n+β+2)^(d+13)*2^a) ≤ (n+β+2)^(d+14)*2^a := by
    rw [Nat.pow_succ _ (d+13),Nat.mul_comm _ (n+β+2),Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have extra : (n+β+2)^(d+13)*2^(1371616630*n/1000000000 + e n) ≤
      (n+β+2)^(d+14)*2^(1371616630*n/1000000000 + e n) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  have pass := (impl n β hn hb f g hf hg).mono (Nat.le_refl _) (Nat.le_trans space extra) width
  have step := step_of_pass pass hf hg (Nat.le_trans high extra) bits
  apply step.mono _ (Nat.le_refl _) (Nat.le_refl _)
  have room := Nat.le_trans (Nat.le_max_left ..) one
  have large := grow (1484513816*n/1000000000 + e n)
  unfold routeBound Copy.inputBound at *
  omega

end MSSC.RAM.Flow.Scale
