import MSSC.PackLetter
import MSSC.PackRouteRate

/-! Walsh characters on a specified set of active coordinates. -/
namespace MSSC.Pack.Walsh
open Covering Mask RAM.Flow
variable {n : Nat} {X : Type}

def sign (b : Bool) : Int := if b then -1 else 1

def toggle (x y : Fin n → Bool) (i : Fin n) := addBit (x i) (y i)

def phase (s x : Fin n → Bool) := times (List.finRange n) (fun i => sign (s i && x i))

theorem phase_add (s x y : Fin n → Bool) :
    phase s (toggle x y) = phase s x * phase s y := by
  unfold phase
  generalize List.finRange n = l
  induction l with
  | nil => simp [times]
  | cons i l ih =>
    have e : sign (s i && toggle x y i) = sign (s i && x i) * sign (s i && y i) := by
      unfold toggle
      cases s i <;> cases x i <;> cases y i <;> rfl
    rw [times_cons,e,ih,times_cons,times_cons]
    ac_rfl

theorem phase_comm (s x : Fin n → Bool) : phase s x = phase x s := by
  simp [phase,Bool.and_comm]

theorem phase_zero (s x : Fin n → Bool)
    (h : ∀ i, s i = true → x i = false) : phase s x = 1 := by
  have e : ∀ i, sign (s i && x i) = 1 := by
    intro i
    cases p : s i with
    | false => rfl
    | true => rw [h i p]; rfl
  unfold phase
  simp only [e]
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih => rw [times_cons,ih]; rfl

theorem phase_binary (s x : Fin n → Bool) : phase s x = 1 ∨ phase s x = -1 := by
  have p := phase_add s x x
  rw [phase_zero _ _ (by intro i _; unfold toggle; cases x i <;> rfl)] at p
  have sq : (phase s x - 1) * (phase s x + 1) = 0 := by grind
  rcases Int.mul_eq_zero.mp sq with e | e <;> omega

def oneBit (i : Fin n) (j : Fin n) := decide (j=i)

theorem phase_bit (x : Fin n → Bool) (i : Fin n) (on : x i = true) :
    phase (oneBit i) x = -1 := by
  have e : ∀ j, sign (oneBit i j && x j) = if j=i then -1 else 1 := by
    intro j
    by_cases u : j=i <;> simp [oneBit,u,on,sign]
  unfold phase
  simp only [e]
  have l : ∀ xs : List (Fin n), xs.Nodup →
      times xs (fun j => if j=i then -1 else 1) = if i ∈ xs then -1 else 1 := by
    intro xs
    induction xs with
    | nil => simp [times]
    | cons j xs ih =>
      intro nd
      obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
      rw [times_cons,ih tail]
      by_cases q : j=i
      · subst j; simp [off]
      · simp [q,Ne.symm q]
  simpa using l _ (List.nodup_finRange _)

theorem accum_perm {xs ys : List X} (p : xs.Perm ys) (f : X → Int) :
    accum xs f = accum ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [accum_cons,accum_cons,ih]
  | swap => simp only [accum_cons]; omega
  | trans _ _ h k => exact h.trans k

def swapBit (i : Fin n) (p : Index n) := mask (toggle (oneBit i) (bitsOf p))

theorem swapBit_bits (i : Fin n) (p : Index n) :
    bitsOf (swapBit i p) = toggle (oneBit i) (bitsOf p) := funext (mask_bit _)

theorem swapBit_twice (i : Fin n) (p : Index n) : swapBit i (swapBit i p) = p := by
  apply index_ext
  intro j
  change bitsOf (swapBit i (swapBit i p)) j = bitsOf p j
  rw [swapBit_bits,swapBit_bits]
  unfold toggle
  cases oneBit i j <;> cases bitsOf p j <;> rfl

theorem swapBit_perm (s : Fin n → Bool) (i : Fin n) (hi : s i = true) :
    ((OrbitK.reps s).map (swapBit i)).Perm (OrbitK.reps s) := by
  have nd := OrbitK.reps_nodup s
  have nd' : ((OrbitK.reps s).map (swapBit i)).Nodup :=
    nd.map _ fun x y ne e => ne (by rw [← swapBit_twice i x,e,swapBit_twice])
  have h : ∀ p ∈ OrbitK.reps s, swapBit i p ∈ OrbitK.reps s := by
    intro p hp
    apply (OrbitK.mem_reps ..).mpr
    intro j hj
    by_cases e : j=i
    · rwa [e]
    · rw [swapBit_bits] at hj
      exact (OrbitK.mem_reps _ _).mp hp j (by simpa [toggle,oneBit,e,addBit] using hj)
  apply (List.perm_ext_iff_of_nodup nd' nd).mpr
  intro p
  rw [List.mem_map]
  constructor
  · rintro ⟨u,hu,rfl⟩; exact h u hu
  · intro hp; exact ⟨_,h p hp,swapBit_twice i p⟩

open scoped Classical

theorem orthogonal (s x : Fin n → Bool) :
    accum (OrbitK.reps s) (fun p => phase (bitsOf p) x) =
      if ∀ i, s i = true → x i = false then (2:Int)^OrbitK.wt s else 0 := by
  split
  · rename_i h
    have e : accum (OrbitK.reps s) (fun p => phase (bitsOf p) x) =
        accum (OrbitK.reps s) (fun _ => 1) :=
      accum_congr fun p hp => phase_zero _ _ (fun i hi => h i ((OrbitK.mem_reps _ _).mp hp i hi))
    rw [e,accum,List.map_const',List.sum_replicate_int,OrbitK.reps_length]
    simp
  · rename_i h
    have a : ∃ i, s i = true ∧ x i = true := by
      apply Classical.byContradiction; intro none
      exact h fun i hi => Bool.eq_false_iff.mpr (fun hx => none ⟨i,hi,hx⟩)
    obtain ⟨i,si,xi⟩ := a
    have g := accum_perm (swapBit_perm s i si) (fun p => phase (bitsOf p) x)
    rw [accum_map] at g
    have t : ∀ p, phase (bitsOf (swapBit i p)) x = -1 * phase (bitsOf p) x := by
      intro p
      rw [swapBit_bits,phase_comm,phase_add,phase_comm x (oneBit i),phase_bit x i xi,phase_comm]
    simp only [t,mul_accum] at g
    omega

end MSSC.Pack.Walsh
