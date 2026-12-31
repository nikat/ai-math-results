import MSSC.ShapeMasks

/-! Linear masks in address order. Each generator doubles the tape by
appending a translated copy. Coordinates are introduced from last to
first, so the most recently introduced bit splits the tape in half. -/
namespace MSSC.RAM.Flow.ShiftK
open Covering

variable {n k : Nat}

/-- The unit addresses, last coordinate first. -/
def generators : (k : Nat) → List (Mask.Addr k)
  | 0 => []
  | k+1 => (generators k).map (.cons false ·) ++ [.cons true (Mask.zeroAddr k)]

def basis (D : MapSpec n) : List Nat :=
  (generators D.bits).map fun u => (mask (D.D u)).val

def expand (xs : List Nat) (w : Nat) := xs ++ xs.map fun v => v ^^^ w

def table (ws : List Nat) := ws.foldl expand [0]

theorem generators_length (k : Nat) : (generators k).length = k := by
  induction k <;> simp [generators, *]

theorem basis_length (D : MapSpec n) : (basis D).length = D.bits := by
  rw [basis,List.length_map,generators_length]

theorem basis_lt (D : MapSpec n) : ∀ w ∈ basis D, w < 2^n := by
  intro w hw
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
  exact (mask (D.D u)).isLt

theorem expand_length (xs : List Nat) (w : Nat) : (expand xs w).length = 2*xs.length := by
  rw [expand,List.length_append,List.length_map,Nat.two_mul]

theorem expand_lt {xs : List Nat} {w : Nat}
    (hx : ∀ v ∈ xs, v < 2^n) (hw : w < 2^n) :
    ∀ v ∈ expand xs w, v < 2^n := by
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · exact hx _ h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  exact Nat.xor_lt_two_pow (hx _ hu) hw

theorem fold_length (ws xs : List Nat) :
    (ws.foldl expand xs).length = xs.length * 2^ws.length := by
  induction ws generalizing xs with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons,ih,expand_length,List.length_cons,Nat.pow_succ]
    ac_rfl

theorem fold_lt {ws xs : List Nat}
    (hw : ∀ w ∈ ws, w < 2^n) (hx : ∀ v ∈ xs, v < 2^n) :
    ∀ v ∈ ws.foldl expand xs, v < 2^n := by
  induction ws generalizing xs with
  | nil => exact hx
  | cons w ws ih =>
    rw [List.foldl_cons]
    exact ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))
      (expand_lt hx (hw w List.mem_cons_self))

theorem table_length (ws : List Nat) : (table ws).length = 2^ws.length := by
  simp [table,fold_length]

theorem table_append (ws : List Nat) (w : Nat) :
    table (ws ++ [w]) = expand (table ws) w := by
  rw [table,List.foldl_append]
  rfl

private theorem translate_zero (u : Mask.Addr k) :
    Mask.translate u (Mask.zeroAddr k) = u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [Mask.zeroAddr,Mask.translate,ih]
    cases b <;> rfl

/-- The encoded map respects addition of addresses, including
generators whose images are zero or repeated. -/
theorem translate_val (f : Mask.Addr k → Fin n → Bool) (lin : Mask.LinearMask f)
    (u v : Mask.Addr k) :
    (mask (f (Mask.translate u v))).val = (mask (f u)).val ^^^ (mask (f v)).val := by
  let z : Index n := ⟨(mask (f u)).val ^^^ (mask (f v)).val,
    Nat.xor_lt_two_pow (mask (f u)).isLt (mask (f v)).isLt⟩
  suffices mask (f (Mask.translate u v)) = z from congrArg Fin.val this
  apply index_ext
  intro i
  simp only [z,Nat.testBit_xor,mask_bit,lin u v i]
  cases f u i <;> cases f v i <;> rfl

theorem table_generators (f : Mask.Addr k → Fin n → Bool) (lin : Mask.LinearMask f) :
    table ((generators k).map fun u => (mask (f u)).val) =
      (addresses k).map fun u => (mask (f u)).val := by
  induction k with
  | zero =>
    let z : Index n := ⟨0,Nat.two_pow_pos _⟩
    have eq : mask (f .nil) = z := by
      apply index_ext
      intro i
      rw [mask_bit,show f .nil i = false from Mask.mask_zero f lin i]
      simp [z]
    simp [generators,table,addresses,eq,z]
  | succ k ih =>
    let low := fun u : Mask.Addr k => f (.cons false u)
    have linear : Mask.LinearMask low :=
      fun u v i => lin (.cons false u) (.cons false v) i
    simp only [generators,addresses,List.map_append,List.map_map,Function.comp_def,
      List.map_cons,List.map_nil,table_append]
    rw [show table ((generators k).map fun u => (mask (f (.cons false u))).val) =
        (addresses k).map fun u => (mask (f (.cons false u))).val from ih low linear,
      expand,List.map_map]
    apply congrArg (List.append _)
    apply List.map_congr_left
    intro u _
    rw [Function.comp_apply,← translate_val f lin,Mask.translate,translate_zero]
    rfl

theorem table_basis (D : MapSpec n) :
    table (basis D) = (addresses D.bits).map (fun u => (mask (D.D u)).val) :=
  table_generators D.D D.linear

end MSSC.RAM.Flow.ShiftK
