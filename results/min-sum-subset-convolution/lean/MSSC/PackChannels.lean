import MSSC.PackPlane

/-! Initialization of the three value arrays and three next-bit
arrays from an unmodified scaled tape. The six arrays are paid for
once per role permutation. -/
namespace MSSC.Edition2
open RAM RAM.Flow Covering

variable {I : Type} {S : Scope I} {g : Nat} {q : I → Tape g}

def putAll (S : Scope I) (q : I → Tape g) (z : Nat) : List (Plane g) → I → Mem
  | [] => S.data
  | F::fs => putAll (S.update (putPlane S q z F)) q (z+1) fs

theorem Live.prepareAll (h : Live S q) (z : Nat) (fs : List (Plane g))
    (ready : ∀ F ∈ fs, ReadPlane F)
    (room : ∀ x, (132+z+fs.length)*2^(q x).n ≤ (q x).off+S.h x) :
    Write S (putAll S q z fs) (fun x => 2^(q x).n) := by
  induction fs generalizing z S with
  | nil => exact (Write.skip S).mono fun _ => Nat.zero_le _
  | cons F fs ih =>
    have step := h.prepare z (ready F List.mem_cons_self) (fun x => Nat.le_trans
      (Nat.mul_le_mul_right _ (by rw [List.length_cons]; omega)) (room x))
    apply step.comp
    apply ih (h.put z F) (z+1) (fun f hf => ready _ (List.mem_cons_of_mem _ hf))
    intro x
    have eq : 132+(z+1)+fs.length = 132+z+(F::fs).length := by rw [List.length_cons]; omega
    rw [eq]
    exact room x

theorem putAll_below (z : Nat) (fs : List (Plane g)) (x : I) (j : Nat)
    (small : j < (q x).base z) :
    putAll S q z fs x j = S.data x j := by
  induction fs generalizing z S with
  | nil => rfl
  | cons F fs ih =>
    have next : j < (q x).base (z+1) := by
      have a := (q x).end_base z
      have b := (q x).end_base (z+1)
      rw [←Nat.add_assoc,Nat.succ_mul] at b
      have := Nat.two_pow_pos (q x).n
      omega
    rw [putAll,ih _ next]
    exact ite_eq_right (by omega)

theorem putAll_at (z : Nat) (fs : List (Plane g)) (x : I)
    (a : Fin fs.length) (i : Index (q x).n) :
    putAll S q z fs x ((q x).base (z+a.val)+i.val) = fs.get a (q x) i := by
  induction fs generalizing z S with
  | nil => exact Fin.elim0 a
  | cons F fs ih =>
    cases a using Fin.cases with
    | zero =>
      have eq : (q x).base z + i.val < (q x).base (z+1) := by
        have a := (q x).end_base z
        have b := (q x).end_base (z+1)
        have := i.isLt
        rw [←Nat.add_assoc,Nat.succ_mul] at b
        omega
      simp only [Fin.val_zero,Nat.add_zero]
      rw [putAll,putAll_below _ _ _ _ eq]
      exact putPlane_get z F x i
    | succ a =>
      have eq : z+a.succ.val = z+1+a.val := by simp; omega
      rw [putAll,eq]
      exact ih (S:=S.update (putPlane S q z F)) (z+1) a

def channels (g : Nat) (r : Roles) : List (Plane g) :=
  [fun t => t.X r,fun t => t.Y r,fun t => t.Z r,fun t => t.digit (r.inv 0),
   fun t => t.digit (r.inv 1),fun t i => t.digit (r.inv 2) (complement i)]

theorem channels_ready (g : Nat) (r : Roles) : ∀ F ∈ channels g r, ReadPlane F := by
  intro F hF
  simp only [channels,List.mem_cons,List.not_mem_nil,or_false] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl|rfl <;> intro I S q h i idx
  · exact (h.roles (i:=i) idx r).1
  · exact (h.roles (i:=i) idx r).2.1
  · exact (h.roles (i:=i) idx r).2.2
  · exact (h.role (i:=i) idx (r.inv 0)).2
  · exact (h.role (i:=i) idx (r.inv 1)).2
  · exact (h.role (i:=fun x => complement (i x)) (h.comp (i:=i) idx) (r.inv 2)).2

theorem Live.channels (h : Live S q) (r : Roles)
    (room : ∀ x, 138*2^(q x).n ≤ (q x).off+S.h x) :
    Write S (putAll S q 0 (channels g r)) (fun x => 2^(q x).n) :=
  h.prepareAll 0 _ (channels_ready g r) room

end MSSC.Edition2
