import MSSC.DonorTensor

/-! Pack the suffix coordinates into equal binary blocks. An absent
coordinate contributes zero and repeated coordinates keep their multiplicity. -/
namespace MSSC.RAM.Flow.DonorK
open Covering

variable {n w d : Nat} (loc : Fin d → Fin w → Option (Fin n)) (E R T : Index n)

def pack : Kron.Word (2^w) d := fun i =>
  Kron.index (fun k : Fin w =>
    if ((loc i k).map (bitsOf E)).getD false then (1 : Fin 2) else 0)

theorem pack_bit (i : Fin d) (k : Fin w) :
    (Kron.bit (pack loc E) i k).val =
      if ((loc i k).map (bitsOf E)).getD false then 1 else 0 := by
  rw [Kron.bit,pack,Kron.unindex_index]
  split <;> rfl

private theorem binary_iff (x y z : Bool) :
    (if x then 1 else 0 : Nat) + (if y then 1 else 0) = (if z then 1 else 0) ↔
      (x && y) = false ∧ (x || y) = z := by
  cases x <;> cases y <;> cases z <;> decide

theorem pack_iff :
    Kron.suffixDisjoint (pack loc E) (pack loc R) (pack loc T) ↔
      ∀ j, (∃ i k, loc i k = some j) →
        (bitsOf E j && bitsOf R j) = false ∧ (bitsOf E j || bitsOf R j) = bitsOf T j := by
  simp only [Kron.suffixDisjoint,pack_bit,binary_iff]
  constructor
  · rintro h j ⟨i,k,e⟩
    simpa only [e,Option.map_some,Option.getD_some] using h i k
  · intro h i k
    cases e : loc i k with
    | none => simp
    | some j => exact h j ⟨i,k,e⟩

def coords : List (Fin n) :=
  ((List.ofFn fun i => List.ofFn (loc i)).flatten).filterMap id

theorem mem_coords (j : Fin n) :
    j ∈ coords loc ↔ ∃ i k, loc i k = some j := by
  rw [coords,List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,eq⟩
    obtain ⟨l,hl,h⟩ := List.mem_flatten.mp hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨i,k,eq⟩
  · rintro ⟨i,k,eq⟩
    exact ⟨_,List.mem_flatten.mpr
      ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨k,rfl⟩⟩,eq⟩

private theorem count_ofFn {α : Type} (f : Fin w → α) (p : α → Bool) :
    (List.ofFn f).countP p = Kron.tally w (fun k => if p (f k) then 1 else 0) := by
  induction w with
  | zero => simp [Kron.tally]
  | succ w ih =>
    rw [List.ofFn_succ,List.countP_cons,ih,Kron.tally,Kron.tally,List.ofFn_succ,List.sum_cons]
    exact Nat.add_comm _ _

theorem pack_weight : Kron.suffixWeight (pack loc E) = (coords loc).countP (bitsOf E) := by
  simp only [Kron.suffixWeight,pack_bit,coords,List.countP_filterMap,List.countP_flatten,
    List.map_ofFn,Function.comp_def,count_ofFn]
  rfl

end MSSC.RAM.Flow.DonorK
