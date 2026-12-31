import MSSC.ChunkSpace
import MSSC.ArchiveCost

/-! Each split provisions a single local buffer, reused for every
stage and every chunk. Its size depends on that split's keys. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Bundle ArchiveK

variable {n i : Nat} (ps : List (Part n)) (d J : Nat)

def space (p : Part n) := reserve J (fun _ => storage n p.keys.length) p

theorem space_room (p : Part n) (a : Nat) (hi : i < J) :
    PayK.reservedLimit n a (2^(p.maps i).bits) p.keys.length (storage n p.keys.length) ≤
      a+space J p :=
  reserve_room J (fun _ => storage n p.keys.length) p a hi

theorem site {base : Nat} (nd : ps.Nodup) (start : 135*2^n+6 ≤ d)
    (high : bottom ps d J (space J) ≤ base) :
    ∀ i < J, ∀ p ∈ ps, (plan ps d J (space J)).Site p i J (storage n p.keys.length) base := by
  intro i hi p hp
  obtain ⟨lo,upper⟩ := plan_range ps d J (space J) nd hp
  refine ⟨.refl _,?_,Nat.le_refl _,?_,?_⟩
  · have := Nat.two_pow_pos n
    unfold top at lo
    omega
  · rw [setup_eq]
    exact space_room J p _ hi
  · rw [KeyK.within_eq] at upper
    have := Nat.two_pow_pos n
    omega

theorem storage_sum :
    (ps.map fun p => storage n p.keys.length).sum = 9*keyCount ps+ps.length*(5*2^n) := by
  induction ps with
  | nil => simp [keyCount]
  | cons p ps ih =>
    simp only [keyCount,storage,List.map_cons,List.sum_cons,List.length_cons,
      Nat.succ_mul ps.length] at ih ⊢
    omega

theorem space_le (p : Part n) (bits : ∀ i < J, (p.maps i).bits ≤ n) :
    space J p ≤ 138*p.keys.length+72*2^n+8 := by
  have cap := reserve_le J (fun _ => storage n p.keys.length) p bits
    (fun _ _ => Nat.le_refl _)
  unfold space
  exact Nat.le_trans cap (by unfold storage; omega)

theorem space_sum_le (bits : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ n) :
    (ps.map (space J)).sum ≤ 138*keyCount ps+ps.length*(72*2^n+8) := by
  induction ps with
  | nil => simp [keyCount]
  | cons p ps ih =>
    have part := space_le J p (bits p List.mem_cons_self)
    have tail := ih (fun q hq => bits q (List.mem_cons_of_mem _ hq))
    simp only [keyCount,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul ps.length] at tail ⊢
    omega

theorem space_sum_linear (bits : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ n) :
    (ps.map (space J)).sum ≤ 138*(keyCount ps+ps.length*2^n) := by
  apply Nat.le_trans (space_sum_le ps J bits)
  rw [Nat.mul_add 138,Nat.mul_left_comm 138 ps.length]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by have := Nat.two_pow_pos n; omega)) _

private theorem sum_le {α : Type} (xs : List α) (f : α → Nat) {k : Nat}
    (h : ∀ x ∈ xs, f x ≤ k) : (xs.map f).sum ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ k]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem bottom_le (bits : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ n) :
    bottom ps d J (space J) ≤ d+1+140*keyCount ps+12*shapeCount ps+
      ps.length*(48+4*J+4*n+90*2^n+J*n) := by
  have bank := sum_le ps (fun p => (bases p J).length) (fun p hp => bases_le J p (bits p hp))
  have localSpace := space_sum_le ps J bits
  rw [bottom_eq]
  simp only [Nat.mul_add ps.length] at localSpace ⊢
  rw [Nat.mul_left_comm ps.length 72] at localSpace
  rw [Nat.mul_left_comm ps.length 18,Nat.mul_left_comm ps.length 90]
  omega

theorem bottom_linear (bits : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ n)
    (shapes : ∀ p ∈ ps, p.plan.B.length ≤ 2^n) (stages : J*(n+4) ≤ 2^n) :
    bottom ps d J (space J) ≤ d+1+140*keyCount ps+155*(ps.length*2^n) := by
  have sh : shapeCount ps ≤ ps.length*2^n := sum_le ps _ shapes
  have large := Nat.lt_two_pow_self (n:=n)
  rw [Nat.mul_add,Nat.mul_comm J 4] at stages
  have coeff : 48+4*J+4*n+90*2^n+J*n ≤ 143*2^n := by omega
  have terms := Nat.mul_le_mul_left ps.length coeff
  rw [Nat.mul_left_comm ps.length 143] at terms
  have raw := bottom_le ps d J bits
  omega

end MSSC.RAM.Flow.ChunkK
