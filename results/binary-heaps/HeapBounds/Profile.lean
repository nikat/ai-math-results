import HeapBounds.Slots

/-! Counting the seven-key profiles inside unrestricted permutations.
The sums here are over permutations, not output shapes. -/
namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
open HeapBounds.Seven Finset
open scoped Classical
noncomputable section

open HeapBounds.Seven.Path

theorem flags_marks (t : Block) : flags t = encodeFlags (marks t) := rfl

theorem encode_inj : Function.Injective encodeFlags := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> norm_num [encodeFlags]

theorem pair_read (a : Marks) : pair table (encodeFlags a) =
    (moments (encodeFlags a) false,moments (encodeFlags a) true) := by
  rw [pair,table,List.getElem?_map,List.getElem?_range (flag_bound a)]
  rfl

def family (a : Marks) (f : Bool) : Finset (Ranks 7) :=
  univ.filter fun w => marks (sevenBlock w) = a ∧ winner (sevenBlock w) = f

theorem family_sums (a : Marks) (f : Bool) (g : Block → ℕ) :
    (∑ w ∈ family a f, g (sevenBlock w)) =
      ((sample (encodeFlags a) f).map g).sum := by
  let test (t : Block) := flags t == encodeFlags a && winner t == f
  have on (w : Ranks 7) :
      (test (sevenBlock w) = true) ↔ marks (sevenBlock w) = a ∧ winner (sevenBlock w) = f := by
    simp only [test,Bool.and_eq_true,beq_iff_eq,flags_marks,encode_inj.eq_iff]
  let right (l : List Block) := ((l.filter test).map g).sum
  have evals (l : List Block) :
      right l = (l.map (fun b => if test b then g b else 0)).sum := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      by_cases h : test b = true <;> simp [right,h] at ih ⊢ <;> exact ih
  change _ = right (inputs.map build)
  rw [evals,List.map_map,← List.sum_toFinset _ inputs_once,← array_enum,
    sum_image array_inj.injOn,family,sum_filter]
  apply sum_congr rfl
  intro w _
  change _ = if test (sevenBlock w) then g (sevenBlock w) else 0
  simp only [on]

theorem read_moments (a : Marks) (f : Bool) :
    moments (encodeFlags a) f =
      ((family a f).card,∑ w ∈ family a f, leaf (sevenBlock w)) := by
  have one := family_sums a f (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one,List.map_const',List.sum_const_nat] at one
  exact Prod.ext one.symm (family_sums a f leaf).symm

theorem all_marks (a : Marks) :
    (∑ w : Ranks 7, if marks (sevenBlock w) = a then 1 else 0 : ℕ) =
      n table (encodeFlags a) := by
  rw [n,pair_read,read_moments,read_moments]
  change _ = (family a false).card + (family a true).card
  have eq (f : Bool) : (family a f).card =
      (∑ w : Ranks 7, if marks (sevenBlock w) = a ∧ winner (sevenBlock w) = f then 1 else 0 : ℕ) := by
    rw [sum_boole,Nat.cast_id]
    rfl
  rw [eq,eq,← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  cases h : winner (sevenBlock w) <;> simp

def slotsPer (e : Rise) (j : ℕ) : ℕ :=
  match e with
  | .seven => 1
  | .three => 2
  | .leaf => 10 - 2*j
  | .none => 2*j + 2

theorem slot_sum (a : Marks) (f : Bool) (e : Rise) :
    (∑ w ∈ family a f, slotsPer e (leafIndex w).val) =
      slotCount table (encodeFlags a) f (encodeRise e) := by
  have h (w : Ranks 7) (_ : w ∈ family a f) : 2 * leaf (sevenBlock w) ≤ 10 := by
    have := (sevenShape w).2.2.2
    omega
  rw [slotCount,pair_read,read_moments,read_moments]
  cases f <;> cases e <;>
    simp only [leafIndex_val,slotsPer,encodeRise,Bool.false_eq_true,ite_false,ite_true,
      sum_tsub_distrib _ h,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one] <;>
    simp only [Nat.mul_comm _ 2,Nat.mul_comm _ 10]

end
end HeapBounds.Inventory.Lower.Fifteen.Allocation
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.slot_sum
