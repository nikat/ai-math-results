import MSSC.ChooseDescriptions

/-! The same partition of the positions gives one weight layer for
each projection. Empty slices impose the literal quota zero. -/
namespace MSSC.Covering.Tier
open Mixed Quota Join

variable {n : Nat} {p : List Nat} {is : List (Fin n)} {B : Shape}
  {c : Cut n} {q w : List Tint} {v : Index n}

def parts (f : List Tint → Nat) : List (Fin n) → Shape → List (Part n)
  | _, [] => []
  | xs, q::B => ⟨xs.take q.length, f q⟩ :: parts f (xs.drop q.length) B

theorem parts_length (f : List Tint → Nat) (is : List (Fin n)) (B : Shape) :
    (parts f is B).length = B.length := by
  induction B generalizing is <;> simp [parts, *]

theorem parts_coords (f : List Tint → Nat) (len : is.length = B.flatten.length) :
    coordinates (parts f is B) = is := by
  induction B generalizing is with
  | nil =>
    have : is = [] := by simpa using len
    subst is; rfl
  | cons q B ih =>
    rw [List.flatten_cons,List.length_append] at len
    rw [parts,coordinates,List.flatMap_cons,←coordinates,ih (by rw [List.length_drop]; omega)]
    exact List.take_append_drop ..

theorem parts_match (f g : List Tint → Nat) {s : Part n} (h : s ∈ parts f is B) :
    ∃ t ∈ parts g is B, t.positions = s.positions := by
  induction B generalizing is with
  | nil => cases h
  | cons q B ih =>
    rw [parts,List.mem_cons] at h
    rw [parts]
    rcases h with rfl | h
    · exact ⟨_, List.mem_cons_self,rfl⟩
    obtain ⟨t,ht,eq⟩ := ih h
    exact ⟨t,List.mem_cons_of_mem _ ht,eq⟩

theorem parts_bound {f : List Tint → Nat} (small : ∀ z, f z ≤ z.length)
    (len : B.flatten.length ≤ n) {s : Part n} (h : s ∈ parts f is B) :
    s.quota ≤ n+1 := by
  induction B generalizing is with
  | nil => cases h
  | cons q B ih =>
    rw [List.flatten_cons,List.length_append] at len
    rw [parts,List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_trans (small _) (by omega)
    exact ih (by omega) h

theorem layer_cons {ps : List (Part n)} {s : Part n} :
    Layer (s::ps) v ↔ s.positions.countP (bitsOf v) = s.quota ∧ Layer ps v := by
  simp only [Layer,List.forall_mem_cons]

def positions (n : Nat) (p : List Nat) : List (Fin n) :=
  p.filterMap fun i => if h : i < n then some ⟨i,h⟩ else none

theorem positions_values (h : ∀ i ∈ p, i < n) :
    (positions n p).map Fin.val = p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    have eq := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [positions,List.filterMap_cons,dite_eq_left (h i List.mem_cons_self)]
    exact congrArg (List.cons i) eq

theorem positions_perm (hp : (List.range n).Perm p) :
    (positions n p).Perm (List.finRange n) := by
  have eq := positions_values (fun i hi => List.mem_range.mp (hp.mem_iff.mpr hi))
  apply Join.perm_of_nodup
  · apply List.Pairwise.of_map (S:=Ne) Fin.val (fun _ _ ne h => ne (congrArg _ h))
    rw [eq]
    exact hp.nodup List.nodup_range
  · exact List.nodup_finRange n
  · intro i
    have e : i.val ∈ (positions n p).map Fin.val := by
      rw [eq]; exact hp.mem_iff.mp (List.mem_range.mpr i.isLt)
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp e
    exact iff_of_true (Fin.ext eq ▸ hj) (List.mem_finRange _)

theorem read_positions (hp : (List.range n).Perm p) (w : Word n) :
    readOrder p (List.ofFn w) = (positions n p).map w := by
  have eq := positions_values (fun i hi => List.mem_range.mp (hp.mem_iff.mpr hi))
  unfold readOrder
  conv => lhs; rw [← eq,List.map_map]
  apply List.map_congr_left
  intro i _
  simp [List.getElem?_ofFn]

end MSSC.Covering.Tier
