import MSSC.Select

/-!
Combine pools of genuine and moving events in one integer potential.
A pool with capacity k > 0 contributes D/k per remaining event. The
denominator for a zero capacity is one and such a pool must be empty.
The same D is retained through every screen and deletion of pools.
-/
namespace MSSC.Joint
open Select

structure Pool where
  cap : Nat
  events : List Event

def den (P : Pool) : Nat := max 1 P.cap

def common (ps : List Pool) : Nat := (ps.map den).prod

def poolEvents (D : Nat) (P : Pool) : List Event :=
  P.events.map fun e => {e with weight := D / den P}

def flatten (D : Nat) (ps : List Pool) : List Event := ps.flatMap (poolEvents D)

def mass (D : Nat) (ps : List Pool) : Nat := total (flatten D ps)

def Compatible (D : Nat) (ps : List Pool) : Prop :=
  ∀ P ∈ ps, P.events.length ≤ P.cap ∧ den P ∣ D

def screen (p : Nat) (c : Choice) (ps : List Pool) : List Pool :=
  ps.map fun P => {P with events := P.events.filter (hit p c)}

theorem den_pos (P : Pool) : 0 < den P := Nat.le_max_left 1 P.cap

theorem common_pos (ps : List Pool) : 0 < common ps := by
  induction ps with
  | nil => exact Nat.zero_lt_one
  | cons P ps ih => exact Nat.mul_pos (den_pos P) ih

variable {D : Nat} {ps qs : List Pool} {P : Pool}

theorem den_dvd_common (hp : P ∈ ps) : den P ∣ common ps := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hp
  rw [common, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _

theorem compatible_common (h : ∀ P ∈ ps, P.events.length ≤ P.cap) :
    Compatible (common ps) ps :=
  fun P hp => ⟨h P hp, den_dvd_common hp⟩

theorem Compatible.sublist (h : Compatible D ps) (sub : qs.Sublist ps) :
    Compatible D qs :=
  fun Q hq => h Q (sub.subset hq)

theorem Compatible.screen (h : Compatible D ps) (p : Nat) (c : Choice) :
    Compatible D (screen p c ps) := by
  intro Q hq
  obtain ⟨P,hp,rfl⟩ := List.mem_map.mp hq
  exact ⟨Nat.le_trans (List.length_filter_le _ _) (h P hp).1, (h P hp).2⟩

theorem screen_length (p : Nat) (c : Choice) (ps : List Pool) :
    (screen p c ps).length = ps.length := List.length_map _

theorem flatten_screen (D p : Nat) (c : Choice) (ps : List Pool) :
    flatten D (screen p c ps) = (flatten D ps).filter (hit p c) := by
  rw [flatten, screen, List.flatMap_map, flatten, List.filter_flatMap]
  simp only [poolEvents, List.filter_map]
  rfl

theorem mass_screen (D p : Nat) (c : Choice) (ps : List Pool) :
    mass D (screen p c ps) = score p (flatten D ps) c := by
  rw [mass, flatten_screen, score]

theorem mass_nil (D : Nat) : mass D [] = 0 := rfl

theorem mass_cons (D : Nat) (P : Pool) (ps : List Pool) :
    mass D (P :: ps) = P.events.length * (D / den P) + mass D ps := by
  simp only [mass, total, flatten, List.flatMap_cons, List.map_append, List.sum_append,
    poolEvents, List.map_map, Function.comp_def, List.map_const', List.sum_replicate_nat]

theorem mass_append (D : Nat) (ps qs : List Pool) :
    mass D (ps ++ qs) = mass D ps + mass D qs := by
  simp only [mass, total, flatten, List.flatMap_append, List.map_append, List.sum_append]

theorem mass_sublist (D : Nat) (sub : qs.Sublist ps) : mass D qs ≤ mass D ps := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [mass_cons]; omega
  | cons_cons _ _ ih => rw [mass_cons, mass_cons]; exact Nat.add_le_add_left ih _

theorem mass_le (h : Compatible D ps) : mass D ps ≤ D * ps.length := by
  induction ps with
  | nil => simp [mass_nil]
  | cons P ps ih =>
    have len : P.events.length ≤ den P :=
      Nat.le_trans (h P List.mem_cons_self).1 (Nat.le_max_right ..)
    rw [mass_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (ih fun Q hq => h Q (List.mem_cons_of_mem _ hq))
      (Nat.le_trans (Nat.mul_le_mul_right _ len) (Nat.mul_div_le ..))

theorem individual (h : Compatible D ps) (hp : P ∈ ps) :
    D * P.events.length ≤ mass D ps * P.cap := by
  obtain ⟨len,dvd⟩ := h P hp
  by_cases zero : P.cap = 0
  · rw [Nat.eq_zero_of_le_zero (Nat.le_trans len (Nat.le_of_eq zero)), Nat.mul_zero]
    exact Nat.zero_le _
  have eq : den P = P.cap := Nat.max_eq_right (Nat.pos_of_ne_zero zero)
  have part : P.events.length * (D / den P) ≤ mass D ps := by
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hp
    rw [mass_append, mass_cons]
    omega
  apply Nat.le_trans _ (Nat.mul_le_mul_right P.cap part)
  rw [← eq, Nat.mul_assoc, Nat.div_mul_cancel dvd, Nat.mul_comm]
  exact Nat.le_refl _

end MSSC.Joint
