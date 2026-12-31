import MSSC.ScoreCore

/-! All nonempty fibers of the restriction of a linear mask outside the
right operand have the same size. This gives an exact integer correction
factor even when the map has a nontrivial kernel. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering

variable {n : Nat}

theorem translate_perm {k : Nat} (b : Mask.Addr k) :
    ((addresses k).map (Mask.translate b)).Perm (addresses k) := by
  induction b with
  | nil => exact List.Perm.refl _
  | cons v b ih =>
    rw [addresses,List.map_append,List.map_map,List.map_map]
    have p₀ := ih.map (Mask.Addr.cons false)
    have p₁ := ih.map (Mask.Addr.cons true)
    rw [List.map_map] at p₀ p₁
    cases v
    · exact p₀.append p₁
    · exact (p₁.append p₀).trans List.perm_append_comm

variable (D : MapSpec n) (R : Index n)

def restriction (a : Mask.Addr D.bits) : Nat :=
  (mask fun i => !bitsOf R i && D.D a i).val

theorem restriction_eq (a b : Mask.Addr D.bits) :
    restriction D R a = restriction D R b ↔ D.fixed R (Mask.translate b a) := by
  rw [restriction,restriction,Fin.val_inj]
  constructor
  · intro h i hi
    have eq := congrArg (fun x : Index n => x.val.testBit i.val) h
    simp only [mask_bit,hi,Bool.not_false,Bool.true_and] at eq
    rw [D.linear,eq]
    cases D.D b i <;> rfl
  · intro h
    apply index_ext
    intro i
    rw [mask_bit,mask_bit]
    cases hi : bitsOf R i
    · have z := h i hi
      rw [D.linear] at z
      cases ha : D.D a i <;> cases hb : D.D b i <;> simp [ha,hb,Mask.addBit] at z ⊢
    · rfl

theorem fiber_size (b : Mask.Addr D.bits) :
    (Join.atKey (addresses D.bits) (restriction D R) (restriction D R b)).length =
      D.kernel R := by
  have perm := (translate_perm b).countP_eq (fun a => decide (D.fixed R a))
  rw [List.countP_map] at perm
  rw [MapSpec.kernel,←List.countP_eq_length_filter,←perm,
    Join.atKey,←List.countP_eq_length_filter]
  apply List.countP_congr
  intro a _
  simp only [Function.comp_apply,decide_eq_true_eq,restriction_eq]

theorem kernel_dvd : D.kernel R ∣ 2^D.bits := by
  let xs := addresses D.bits
  let f := restriction D R
  have each (g : Nat) : D.kernel R ∣ (Join.atKey xs f g).length := by
    by_cases e : Join.atKey xs f g = []
    · rw [e,List.length_nil]
      exact Nat.dvd_zero _
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ e
    have hg : f b = g := of_decide_eq_true (List.mem_filter.mp hb).2
    rw [←hg,fiber_size]
    exact Nat.dvd_refl _
  have total (ks : List Nat) :
      D.kernel R ∣ (ks.map (fun g => (Join.atKey xs f g).length)).sum := by
    induction ks with
    | nil => exact Nat.dvd_zero _
    | cons g gs ih =>
      rw [List.map_cons,List.sum_cons]
      exact Nat.dvd_add (each g) ih
  have cover (a : Mask.Addr D.bits) (_ : a ∈ xs) : f a ∈ List.range (2^n) :=
    List.mem_range.mpr (mask (fun i => !bitsOf R i && D.D a i)).isLt
  have h := total (List.range (2^n))
  rw [Join.atKey_sum_eq xs f List.nodup_range cover] at h
  rw [←addresses_length]
  exact h

theorem quotient_mul : (2^D.bits / D.kernel R) * D.kernel R = 2^D.bits :=
  Nat.div_mul_cancel (kernel_dvd D R)

end MSSC.RAM.Flow.CellSumK
