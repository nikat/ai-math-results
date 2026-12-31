import MSSC.ArchiveLayout

/-! Each split reuses its own largest payment workspace across stages.
The archive also contains one generator bank and one mask reader per
split. The number of slices is recorded even when slices are empty. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ScoreK

variable {n t ub r i : Nat} (ps : List (Part n)) (d J : Nat) (B : Nat → Nat)

def reserve (p : Part n) :=
  (((List.range J).map fun j =>
    PayK.reservedLimit n 0 (2^(p.maps j).bits) p.keys.length (B j)).max?).getD 0

theorem reserve_room (p : Part n) (a : Nat) (hi : i < J) :
    PayK.reservedLimit n a (2^(p.maps i).bits) p.keys.length (B i) ≤ a + reserve J B p := by
  let f := fun j => PayK.reservedLimit n 0 (2^(p.maps j).bits) p.keys.length (B j)
  have mem := List.mem_map_of_mem (f:=f) (List.mem_range.mpr hi)
  have bound : f i ≤ reserve J B p := by
    change f i ≤ (((List.range J).map f).max?).getD 0
    cases eq : ((List.range J).map f).max? with
    | none => rw [List.max?_eq_none_iff.mp eq] at mem; contradiction
    | some m => exact (List.max?_eq_some_iff.mp eq).2 _ mem
  unfold f PayK.reservedLimit PayK.payLimit at bound
  unfold PayK.reservedLimit PayK.payLimit
  omega

theorem reserve_site {base : Nat} (nd : ps.Nodup) (start : 135*2^n+6 ≤ d)
    (high : bottom ps d J (reserve J B) ≤ base) :
    ∀ i < J, ∀ p ∈ ps, (plan ps d J (reserve J B)).Site p i J (B i) base := by
  intro i hi
  exact site ps d J _ nd start (fun p _ => reserve_room J B p _ hi) high

theorem reserve_le (p : Part n) (bits : ∀ j < J, (p.maps j).bits ≤ t)
    (cap : ∀ j < J, B j ≤ ub) :
    reserve J B p ≤ 2^t + 2^n + 12*p.keys.length + 14*ub + 8 := by
  let f := fun j => PayK.reservedLimit n 0 (2^(p.maps j).bits) p.keys.length (B j)
  change (((List.range J).map f).max?).getD 0 ≤ _
  cases eq : ((List.range J).map f).max? with
  | none => exact Nat.zero_le _
  | some m =>
    obtain ⟨j,hj,he⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp eq).1
    have pos := List.mem_range.mp hj
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (bits j pos)
    have lim := cap j pos
    unfold f PayK.reservedLimit PayK.payLimit at he
    change m ≤ _
    omega

def shapeCount := (ps.map fun p => p.plan.B.length).sum

theorem bottom_eq (space : Part n → Nat) :
    bottom ps d J space =
      d+1+(ps.map fun p => (bases p J).length).sum+2*keyCount ps+12*shapeCount ps+
      (ps.map space).sum+ps.length*(40+4*J+4*n+18*2^n) := by
  unfold bottom top keyCount shapeCount
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.length_cons,List.sum_cons,Nat.succ_mul ps.length]
    rw [blockWidth,offset]
    omega

private theorem uniform {α : Type} (xs : List α) (f : α → Nat) {k : Nat}
    (h : ∀ x ∈ xs, f x ≤ k) : (xs.map f).sum ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ k]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem bases_le (p : Part n) (bits : ∀ j < J, (p.maps j).bits ≤ t) :
    (bases p J).length ≤ J*t := by
  rw [bases_length]
  simpa only [List.length_range] using uniform (List.range J) (fun j => (p.maps j).bits)
    (fun j hj => bits j (List.mem_range.mp hj))

theorem reserve_sum_le (bits : ∀ p ∈ ps, ∀ j < J, (p.maps j).bits ≤ t)
    (cap : ∀ j < J, B j ≤ ub) :
    (ps.map (reserve J B)).sum ≤
      12*keyCount ps + ps.length*(2^t + 2^n + 14*ub + 8) := by
  induction ps with
  | nil => simp [keyCount]
  | cons p ps ih =>
    have a := reserve_le J B p (bits p List.mem_cons_self) cap
    have b := ih fun q hq => bits q (List.mem_cons_of_mem _ hq)
    simp only [keyCount,List.map_cons,List.length_cons,List.sum_cons,Nat.succ_mul ps.length] at b ⊢
    omega

theorem bottom_le (bits : ∀ p ∈ ps, ∀ j < J, (p.maps j).bits ≤ t)
    (cap : ∀ j < J, B j ≤ ub) :
    bottom ps d J (reserve J B) ≤
      d+1+14*keyCount ps+12*shapeCount ps+
      ps.length*(48+4*J+4*n+19*2^n+J*t+2^t+14*ub) := by
  have a := uniform ps (fun p => (bases p J).length) (fun p hp => bases_le J p (bits p hp))
  have b := reserve_sum_le ps J B bits cap
  rw [bottom_eq]
  simp only [Nat.mul_add ps.length] at b ⊢
  rw [Nat.mul_left_comm ps.length 18,Nat.mul_left_comm ps.length 19]
  omega

theorem bottom_bound {P L : Nat} (bits : ∀ p ∈ ps, ∀ j < J, (p.maps j).bits ≤ t)
    (cap : ∀ j < J, B j ≤ ub) (shape : ∀ p ∈ ps, p.plan.B.length ≤ r)
    (count : ps.length ≤ P) (keys : keyCount ps ≤ L) :
    bottom ps d J (reserve J B) ≤
      d+1+14*L+P*(48+4*J+4*n+19*2^n+J*t+2^t+14*ub+12*r) := by
  refine Nat.le_trans (bottom_le ps d J B bits cap) ?_
  have sh : shapeCount ps ≤ ps.length*r := uniform ps _ shape
  let c := 48+4*J+4*n+19*2^n+J*t+2^t+14*ub
  have m := Nat.mul_le_mul_right (c+12*r) count
  rw [Nat.mul_add ps.length,Nat.mul_left_comm ps.length 12] at m
  change d+1+14*keyCount ps+12*shapeCount ps+ps.length*c ≤ d+1+14*L+P*(c+12*r)
  omega

/-- For a common per-stage report cap, the disjoint layout must
reserve the corresponding buffer in every split. -/
theorem space_lower (space : Part n → Nat) (cap : Nat)
    (bound : ∀ p ∈ ps, 14*cap ≤ space p) :
    d+1+ps.length*(14*cap) ≤ bottom ps d J space := by
  have low : ps.length*(14*cap) ≤ (ps.map space).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.add_comm _ (14*cap)]
      exact Nat.add_le_add (bound p List.mem_cons_self)
        (ih fun q hq => bound q (List.mem_cons_of_mem _ hq))
  rw [bottom_eq]
  omega

theorem site_lower {base cap : Nat} (space : Part n → Nat)
    (ready : ∀ p ∈ ps, (plan ps d J space).Site p i J cap base) :
    d+1+ps.length*(14*cap) ≤ bottom ps d J space := by
  apply space_lower
  intro p hp
  have h := (ready p hp).room
  rw [setup_eq] at h
  unfold PayK.reservedLimit PayK.payLimit at h
  have := Nat.two_pow_pos n
  have := Nat.two_pow_pos (p.maps i).bits
  omega

theorem bottom_ge_cap (hi : i < J) :
    d+1+ps.length*(14*B i) ≤ bottom ps d J (reserve J B) := by
  apply space_lower
  intro p _
  have h := reserve_room J B p 0 hi
  unfold PayK.reservedLimit PayK.payLimit at h
  have := Nat.two_pow_pos n
  have := Nat.two_pow_pos (p.maps i).bits
  omega

end MSSC.RAM.Flow.ArchiveK
