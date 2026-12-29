import ClockSpectra.Extremum
import ClockSpectra.Nine
import ClockSpectra.Reflection

/-!
# Lower bounds on worst optimal length

The nine-token example and the reflection family give complementary
bounds at every cap at least three. At cap zero the only possible
nonzero flip is at the root.
-/

namespace ClockSpectra.Cost

open Reflect.Letter

private def index : Reflect.Letter → Fin 3
  | X => 0
  | Y => 1
  | E => 2

private def letter : Fin 3 → Reflect.Letter
  | 0 => X
  | 1 => Y
  | 2 => E

private def family (m : Nat) : Table (Fin 3) :=
  fun i => (Reflect.table m (letter i)).map index

private theorem family_cap (m : Nat) : Capped (m+3) (family m) := by
  refine ⟨rfl,fun i => ?_⟩
  unfold family
  rw [List.length_map]
  cases letter i with
  | E => exact Nat.zero_le _
  | Y => exact Nat.le_add_left _ _
  | X => simp only [Reflect.table]; split <;> simp <;> omega

private theorem family_length (m k : Nat) :
    ProgramLength (family m) Reflect.omegaMask k ↔
      ProgramLength (Reflect.table m) Reflect.omegaMask k := by
  have eq (i : Reflect.Letter) : (Reflect.table m i).map index = family m (index i) := by
    cases i <;> rfl
  constructor
  · rintro ⟨w,hw,hr⟩
    refine ⟨w.map letter,by rw [List.length_map,hw],(realizes_map index eq).mp ?_⟩
    have inv : index ∘ letter = id := funext (by decide : ∀ i : Fin 3, index (letter i) = i)
    rwa [List.map_map,inv,List.map_id]
  · rintro ⟨w,hw,hr⟩
    exact ⟨w.map index,by rw [List.length_map,hw],(realizes_map index eq).mpr hr⟩

private theorem family_attained (m : Nat) : Attained (m+3) (2*m+3) := by
  have h := Reflect.minimum_linear m
  exact ⟨family m,Reflect.omegaMask,family_cap m,(family_length m _).mpr h.1,
    fun k hk => h.2 k ((family_length m k).mp hk)⟩

theorem worst_lower (L : Nat) (h : 3 ≤ L) : max 19 (2*L-3) ≤ worst L := by
  apply Nat.max_le.mpr
  constructor
  · have cap : Capped L Nine.table :=
      ⟨rfl,fun i => Nat.le_trans ((by decide : ∀ j, (Nine.table j).length ≤ 3) i) h⟩
    exact (worst_spec L).2 19 ⟨_,_,cap,Nine.minimum19⟩
  · apply (worst_spec L).2
    have a := family_attained (L-3)
    rwa [Nat.sub_add_cancel h,show 2*(L-3)+3 = 2*L-3 by omega] at a

theorem worst_zero : worst 0 = 1 := by
  apply Nat.le_antisymm
  · obtain ⟨P,m,hP,⟨w,_,hw⟩,hmin⟩ := (worst_spec 0).1
    have empty (i) : P i = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hP.2 i))
    have erased (x : Bool) (u : List (Fin 3)) : sweep P x u = [] := by
      rw [sweep_stripe]
      simp [show P = fun _ => [] from funext empty]
    have child := realizes_step hw false
    rw [erased] at child
    let v : List (Fin 3) := if m 0 then [2] else []
    have hv : Realizes P v m := by
      apply realizes_iff.mpr
      exact ⟨by cases e : m 0 <;> simp [v,e],fun x => by rw [erased]; exact child⟩
    exact Nat.le_trans (hmin _ ⟨v,rfl,hv⟩) (by unfold v; split <;> decide)
  · let P : Table (Fin 3) := fun _ => []
    refine (worst_spec 0).2 1 ⟨P,pulse,⟨rfl,fun _ => Nat.zero_le _⟩,?_⟩
    exact (minimum_with_eraser (P := P) (e := 2) rfl true zero 1).mpr
      ⟨0,rfl,identity_length_zero _,fun _ _ => Nat.zero_le _⟩

end ClockSpectra.Cost
