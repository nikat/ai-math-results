import MSSC.JointJobs

/-! Construct a moving source directly from masks. A mask is expressed
in the original coordinates and may be zero off a prescribed prefix.
An optional size predicate on the shifted first operand can discard
invalid donors. Each passing address contributes a separate event.
-/
namespace MSSC.Covering
open Mask Mixed Cells RAM

def addresses : (k : Nat) → List (Addr k)
  | 0 => [.nil]
  | k+1 => (addresses k).map (.cons false) ++ (addresses k).map (.cons true)

theorem addresses_length (k : Nat) : (addresses k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [addresses,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ,Nat.mul_two]

theorem addresses_sum (k : Nat) (f : Addr k → Int) :
    ((addresses k).map f).sum = addressSum k f := by
  induction k with
  | zero => simp [addresses,addressSum]
  | succ k ih =>
    rw [addresses,List.map_append,List.sum_append,List.map_map,List.map_map,ih,ih,addressSum]
    rfl

variable {n : Nat}

def bitsOf (x : Index n) : Fin n → Bool := fun i => x.val.testBit i.val

theorem mask_bitsOf (x : Index n) : mask (bitsOf x) = x :=
  index_ext (fun _ => mask_bit _ _)

structure MapSpec (n : Nat) where
  bits : Nat
  D : Addr bits → Fin n → Bool
  linear : LinearMask D
  valid : Index n → Bool

namespace MapSpec

def first (m : MapSpec n) (L R : Index n) (a : Addr m.bits) :=
  mask (shift (bitsOf L) (bitsOf R) (m.D a))

def fixed (m : MapSpec n) (R : Index n) (a : Addr m.bits) : Prop :=
  ∀ i, bitsOf R i = false → m.D a i = false

instance (m : MapSpec n) (R : Index n) (a : Addr m.bits) : Decidable (m.fixed R a) := by
  unfold fixed
  infer_instance

theorem first_eq (m : MapSpec n) (L R : Index n) (a : Addr m.bits) :
    m.first L R a = L ↔ m.fixed R a := by
  rw [first,fixed,←shift_fixed (bitsOf L)]
  constructor
  · intro h
    funext i
    have eq := mask_bit (shift (bitsOf L) (bitsOf R) (m.D a)) i
    rw [h] at eq
    exact eq.symm
  · intro h
    rw [h,mask_bitsOf]

def atAddress (m : MapSpec n) (L R T : Index n) (pair : L.val+R.val = T.val)
    (a : Addr m.bits) : List (Moved n) :=
  if h : m.fixed R a then [] else
  if m.valid (m.first L R a) then
    [⟨m.first L R a,R,T,by
      intro e
      apply h
      exact (m.first_eq L R a).mp (Fin.ext (by omega))⟩]
  else []

def enumerate (m : MapSpec n) (L R T : Index n) (pair : L.val+R.val = T.val) :=
  (addresses m.bits).flatMap (m.atAddress L R T pair)

theorem enumerate_bound (m : MapSpec n) (L R T : Index n) (pair : L.val+R.val = T.val) :
    (m.enumerate L R T pair).length ≤ 2^m.bits := by
  unfold enumerate
  rw [←addresses_length]
  induction addresses m.bits with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have one : (m.atAddress L R T pair a).length ≤ 1 := by
      unfold atAddress
      split
      · simp
      · split <;> simp
    omega

def kernel (m : MapSpec n) (R : Index n) :=
  ((addresses m.bits).filter fun a => decide (m.fixed R a)).length

theorem zero_mem (k : Nat) : zeroAddr k ∈ addresses k := by
  induction k with
  | zero => exact List.mem_cons_self
  | succ k ih => exact List.mem_append_left _ (List.mem_map_of_mem ih)

theorem kernel_pos (m : MapSpec n) (R : Index n) : 0 < m.kernel R :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨zero_mem _,decide_eq_true
    (show m.fixed R (zeroAddr m.bits) from fun i _ => mask_zero _ m.linear i)⟩)

def dense (m : MapSpec n) (L R T : Index n) (test : Index n → Index n → Index n → Bool) :=
  ((addresses m.bits).filter fun a => m.valid (m.first L R a) && test (m.first L R a) R T).length

def moveCount (xs : List (Moved n)) (test : Index n → Index n → Index n → Bool) :=
  (xs.filter fun x => test x.L x.R x.T).length

theorem dense_eq (m : MapSpec n) (L R T : Index n) (pair : L.val+R.val = T.val)
    (valid : m.valid L = true) (test : Index n → Index n → Index n → Bool) :
    m.dense L R T test = m.kernel R * (if test L R T then 1 else 0) +
      moveCount (m.enumerate L R T pair) test := by
  unfold dense kernel moveCount enumerate
  induction addresses m.bits with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append]
    by_cases fixed : m.fixed R a
    · have first := (m.first_eq L R a).mpr fixed
      cases ht : test L R T <;> simp [ht,first,valid,fixed,atAddress] at ih ⊢ <;> omega
    · cases v : m.valid (m.first L R a) <;> cases t : test (m.first L R a) R T <;>
        simp [atAddress,fixed,v,t] at * <;> omega

def enumerateCut (m : MapSpec n) (r : Roles) (x : Cut n) : List (Moved n) :=
  let d := roleCut r x
  m.enumerate d.2 (other d.1 d.2) d.1 (roleCut_add r x)

def allMoves (m : MapSpec n) (r : Roles) (xs : List (Cut n)) :=
  xs.flatMap (m.enumerateCut r)

theorem allMoves_bound (m : MapSpec n) (r : Roles) (xs : List (Cut n)) :
    (m.allMoves r xs).length ≤ xs.length * 2^m.bits := by
  induction xs with
  | nil => simp [allMoves]
  | cons x xs ih =>
    rw [allMoves,List.flatMap_cons,List.length_append,List.length_cons,
      Nat.succ_mul,Nat.add_comm _ (2^m.bits)]
    exact Nat.add_le_add (m.enumerate_bound _ _ _ (roleCut_add r x)) ih

end MapSpec

abbrev MapPlan (n : Nat) := List Tint → List (Cut n) → Nat → MapSpec n

def movingSource (M : MapPlan n) : Source n :=
  fun q cs i => cs.flatMap fun c => (M q c i).allMoves (sortRoles q) c

theorem mapped_correct (β : Nat) (f g : Table n) (p : Policy) (M : MapPlan n)
    (hf : Bounded β f) (hg : Bounded β g) :
    result β (replayReport β f g (jointReplay β f g p (movingSource M))) = reference f g :=
  jointReplay_correct β f g p _ hf hg

end MSSC.Covering
