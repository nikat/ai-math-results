import MSSC.TierParts

/-! The two independent mask tests determine all three colour
counts on a slice, for any permutation of the roles. -/
namespace MSSC.Covering.Tier
open Mixed Quota Join

variable {n : Nat} {p : List Nat} {is : List (Fin n)} {B : Shape}
  {c : Cut n} {q w : List Tint} {v : Index n}

variable (r : Roles)

def first (q : List Tint) := (q.map r.tof).count 0
def second (q : List Tint) := (q.map r.tof).count 1
def target (q : List Tint) := first r q + second r q

theorem target_le (q : List Tint) : target r q ≤ q.length := by
  have sum := count_total (q.map r.tof)
  rw [List.length_map] at sum
  unfold target first second
  omega

theorem first_le (q : List Tint) : first r q ≤ q.length :=
  Nat.le_trans (Nat.le_add_right _ _) (target_le r q)

theorem second_le (q : List Tint) : second r q ≤ q.length :=
  Nat.le_trans (Nat.le_add_left _ _) (target_le r q)

theorem perm_iff (len : w.length = q.length) :
    w.Perm q ↔ target r w = target r q ∧ second r w = second r q := by
  constructor
  · intro h
    have perm := h.map r.tof
    unfold target first second
    rw [perm.count_eq 0,perm.count_eq 1]; simp
  · rintro ⟨a,b⟩
    suffices (w.map r.tof).Perm (q.map r.tof) by
      simpa only [r.map_left] using this.map r.inv
    have x := count_total (w.map r.tof)
    have y := count_total (q.map r.tof)
    rw [List.length_map] at x y
    unfold target first second at a
    unfold second at b
    apply List.perm_iff_count.mpr
    intro i
    have e : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases e with rfl | rfl | rfl <;> omega

theorem counted (is : List (Fin n)) (c : Cut n) (j : Tint) :
    ((is.map (encode c)).map r.tof).count j =
      is.countP (bitsOf (classMask (encode (roleCut r c)) j)) := by
  rw [List.count_eq_countP,List.countP_map,List.countP_map]
  apply List.countP_congr
  intro i _
  simp only [Function.comp_apply,beq_iff_eq,bitsOf,classMask_bit,roleCut,encode_decode]

theorem first_count (is : List (Fin n)) (c : Cut n) :
    first r (is.map (encode c)) = is.countP (bitsOf (roleCut r c).2) := by
  rw [first,counted,classMask_zero (roleCut_legal r c)]

theorem second_count (is : List (Fin n)) (c : Cut n) :
    second r (is.map (encode c)) = is.countP (bitsOf (recipient r c).2) := by
  rw [second,counted,classMask_one (roleCut_legal r c)]
  rfl

theorem split_count {T J : Index n} (h : Valid T J) (is : List (Fin n)) :
    is.countP (bitsOf J) + is.countP (bitsOf (other T J)) = is.countP (bitsOf T) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have sub := (valid_bits T J).mp h i
    rw [List.countP_cons,List.countP_cons,List.countP_cons,other_bit h]
    cases x : bitsOf J i <;> cases y : bitsOf T i <;> simp_all <;> omega

theorem target_count (is : List (Fin n)) (c : Cut n) :
    target r (is.map (encode c)) = is.countP (bitsOf (recipient r c).1) := by
  rw [target,first_count,second_count]
  exact split_count (roleCut_legal r c) is

end MSSC.Covering.Tier
