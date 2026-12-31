import MSSC.FloorFilterTags

/-! All moving occurrences together. Multiplicities in the intermediate
counts collapse to zero or one per occurrence at full precision.
The two guard bits allow a sharper gain than the numerical filter. -/

namespace MSSC.FloorFilter.Tags
open MSSC.Filter MSSC.Select

open Packed

theorem unique_count {os : List Nat} (h : os.Nodup) {x : Nat} :
    os.countP (fun u => x == u) = if x ∈ os then 1 else 0 := by
  induction os with
  | nil => simp
  | cons u os ih =>
    obtain ⟨nd,t⟩ := List.nodup_cons.mp h
    rw [List.countP_cons,ih t]
    by_cases e : x = u
    · simp [e,nd]
    · simp [e]

def residue (m : Nat) (x : Int) : Nat := (x % m).toNat

theorem match_count (cs : List Lane) (x : Int) :
    (offsets cs).countP (fun u : Nat => x % volume cs == (u:Int) % volume cs) =
      if residue (volume cs) x ∈ offsets cs then 1 else 0 := by
  rw [← unique_count (offsets_nodup cs)]
  apply List.countP_congr
  intro u hu
  have a := offsets_lt hu
  have b := positive_volume cs
  have t := Int.emod_nonneg x (show (volume cs:Int) ≠ 0 by omega)
  rw [beq_iff_eq,beq_iff_eq,Int.emod_eq_of_lt (show 0 ≤ (u:Int) by omega) (by omega),residue]
  omega

def chosen (cs : List Lane) (xs : List Event) (n : Nat) :=
  assign xs (offsets cs) (bits cs) n

def hit (cs : List Lane) (g : Table) (e : Event) : Bool :=
  decide (residue (volume cs) (e.result g) ∈ offsets cs)

theorem pay_eq (xs : List Event) (cs : List Lane) (g : Table) :
    pay xs (offsets cs) g (volume cs) = xs.countP (hit cs g) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    unfold pay at *
    rw [List.map_cons,List.sum_cons,List.countP_cons,ih,match_count,Nat.add_comm]
    simp only [hit,decide_eq_true_eq]

def gain (cs : List Lane) := (cs.map Prod.fst).sum + 3*cs.length

theorem gain_eq (cs : List Lane) :
    2^gain cs * (offsets cs).length = volume cs := by
  rw [offsets_length,show 4 = 2^2 by rfl,← Nat.pow_mul,← Nat.pow_add,volume]
  have e : gain cs + 2 * cs.length = bits cs := by unfold gain bits; omega
  rw [e]

theorem price (xs : List Event) (cs : List Lane) (n : Nat)
    (h : ∀ e ∈ xs, e.last < n) :
    2^gain cs * xs.countP (hit cs (chosen cs xs n)) ≤ xs.length := by
  have e := assign_price xs (offsets cs) (bits cs) n h
  rw [← pay_eq,chosen]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (offsets cs).length by
    rw [offsets_length]; exact Nat.pow_pos (by decide))
  rw [Nat.mul_right_comm,gain_eq]
  exact e

theorem price_bits (xs : List Event) (cs : List Lane) (n : Nat)
    (h : ∀ e ∈ xs, e.last < n) :
    2^((cs.map Prod.fst).sum) * xs.countP (hit cs (chosen cs xs n)) ≤ xs.length :=
  Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right ..)))
    (price xs cs n h)

theorem tag_lt (xs : List Event) (cs : List Lane) (n i : Nat) :
    chosen cs xs n i < volume cs := assign_lt ..

end MSSC.FloorFilter.Tags
