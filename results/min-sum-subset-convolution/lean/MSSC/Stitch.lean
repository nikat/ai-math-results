import MSSC.SplitMass

/-!
Refine a list of labelled positions by independent permutations of consecutive
blocks, then read the original colours. The permutation and read theorems
include empty lists and zero-length blocks.
-/
namespace MSSC.Covering

def readOrder {α : Type} [Inhabited α] (order : List Nat) (w : List α) : List α :=
  order.map (fun i => w[i]?.getD default)

theorem readOrder_range {α : Type} [Inhabited α] (w : List α) :
    readOrder (List.range w.length) w = w := by
  unfold readOrder
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hi, Option.getD_some]

theorem readOrder_perm {α : Type} [Inhabited α] {w : List α} {order : List Nat}
    (h : (List.range w.length).Perm order) : w.Perm (readOrder order w) := by
  have p : (readOrder (List.range w.length) w).Perm (readOrder order w) :=
    h.map (fun i => w[i]?.getD default)
  rwa [readOrder_range] at p

/-- Reading the selected positions commutes with applying a function to
the alphabet, since each selected index is in bounds. -/
theorem readOrder_map {α β : Type} [Inhabited α] [Inhabited β]
    {w : List α} {order : List Nat} (h : (List.range w.length).Perm order)
    (f : α → β) : (readOrder order w).map f = readOrder order (w.map f) := by
  unfold readOrder
  rw [List.map_map]
  apply List.map_inj_left.mpr
  intro i hi
  have inside := List.mem_range.mp (h.mem_iff.mpr hi)
  simp [List.getElem?_eq_getElem inside]

def stitch (t : Nat) (orders : List (List Nat)) (xs : List Nat) : List Nat :=
  match orders with
  | [] => []
  | d :: ds => readOrder d (xs.take t) ++ stitch t ds (xs.drop t)

def localRead (t : Nat) : List (List Nat) → List Tint → List Tint
  | [], _ => []
  | d :: ds, w => readOrder d (w.take t) ++ localRead t ds (w.drop t)

private theorem block_lengths {α : Type} {xs : List α} {t k : Nat}
    (len : xs.length = (k+1)*t) :
    (xs.take t).length = t ∧ (xs.drop t).length = k*t := by
  rw [Nat.succ_mul] at len
  rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  exact ⟨rfl,by omega⟩

theorem stitch_perm {t : Nat} {orders : List (List Nat)} {xs : List Nat}
    (h : ∀ d ∈ orders, (List.range t).Perm d) (len : xs.length = orders.length*t) :
    xs.Perm (stitch t orders xs) := by
  induction orders generalizing xs with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul] at len
    rw [List.length_eq_zero_iff.mp len]
    exact .nil
  | cons d ds ih =>
    obtain ⟨lh,lt⟩ := block_lengths (k := ds.length) (t := t) len
    have front : (xs.take t).Perm (readOrder d (xs.take t)) :=
      readOrder_perm (by rw [lh]; exact h d List.mem_cons_self)
    have rest := ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) lt
    have p := front.append rest
    rw [List.take_append_drop] at p
    exact p

theorem stitch_read {t : Nat} {orders : List (List Nat)} {xs : List Nat}
    (h : ∀ d ∈ orders, (List.range t).Perm d) (len : xs.length = orders.length*t)
    (w : List Tint) :
    readOrder (stitch t orders xs) w = localRead t orders (readOrder xs w) := by
  induction orders generalizing xs with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨lh,lt⟩ := block_lengths (k := ds.length) (t := t) len
    have hd : (List.range (xs.take t).length).Perm d := by
      rw [lh]; exact h d List.mem_cons_self
    have rest := ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) lt
    rw [stitch, localRead]
    unfold readOrder at rest
    rw [List.map_drop] at rest
    change (_ ++ _ : List Nat).map (fun i => w[i]?.getD default) = _
    rw [List.map_append, readOrder_map hd, List.map_take, rest]
    rfl

-- The outer order and block orders can both be nontrivial.
#guard stitch 2 [[1,0],[0,1],[1,0]] [3,1,5,2,0,4] == [1,3,5,2,4,0]
#guard stitch 0 [[],[]] [] == []

end MSSC.Covering
