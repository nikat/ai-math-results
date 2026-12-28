import DualColoring.UniformCompact
import DualColoring.WordRAM
import DualColoring.FastZeta
import DualColoring.Derivative
import DualColoring.Field

/-!
# Uniform array computations

Work pairs the result of a fixed algorithm with its word-operation charge.
The cost model uses random access, immutable linked lists and fresh arrays.
Passing a list or array passes a handle. The tabulator constructs the masks
once, evaluates one charged body per mask and materializes the result.
-/
namespace DualColoring.Uniform
open Binary RAM RAM.Word Square Convolution

structure Work (α : Type) where
  val : α
  cost : Nat

variable {α β : Type}

def tick (c : Nat) (x : α) : Work α := ⟨x,c⟩

instance : Monad Work where
  pure x := ⟨x,0⟩
  bind x f := let y := f x.val; ⟨y.val, x.cost + y.cost⟩

@[simp] theorem tick_val (c : Nat) (x : α) : (tick c x).val = x := rfl
@[simp] theorem tick_cost (c : Nat) (x : α) : (tick c x).cost = c := rfl
@[simp] theorem pure_val (x : α) : (pure x : Work α).val = x := rfl
@[simp] theorem pure_cost (x : α) : (pure x : Work α).cost = 0 := rfl
@[simp] theorem bind_val (x : Work α) (f : α → Work β) :
    (x >>= f).val = (f x.val).val := rfl
@[simp] theorem bind_cost (x : Work α) (f : α → Work β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl

def walk (l : List α) (f : α → Work β) : Work (List β) :=
  match l with
  | [] => pure []
  | a :: as => do
    let b ← f a
    let bs ← walk as f
    tick 4 (b :: bs)

@[simp] theorem walk_val (l : List α) (f : α → Work β) :
    (walk l f).val = l.map (fun i => (f i).val) := by
  induction l <;> simp [walk, *]

theorem walk_bound (l : List α) (f : α → Work β) {c : Nat}
    (h : ∀ i ∈ l, (f i).cost ≤ c) : (walk l f).cost ≤ l.length * (c+4) := by
  induction l with
  | nil => simp [walk]
  | cons i l ih =>
    have a := h i List.mem_cons_self
    have b := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [walk,bind_cost,tick_cost,List.length_cons,Nat.succ_mul]
    omega

abbrev Vec := Array Nat

def index : Mask → Nat
  | [] => 0
  | j :: s => 2^j + index s

def read (X : Vec) (s : Mask) := X[index s]?.getD 0

def Rep (S : Supply) (t : Nat) (X : Vec) (x : (tower S.param.ct t).carrier) : Prop :=
  ∀ s ∈ masks (layout t), read X s = enc S (coeff S.param.ct t x s)

theorem size_masks (t : Nat) : (masks (layout t)).length = 2^t := by
  simp [masks_length,layout]

theorem mask_le {t : Nat} {s : Mask} (hs : s ∈ masks (layout t)) : s.length ≤ t := by
  simpa [layout] using (mem_masks.mp hs).length_le

theorem at_index {t : Nat} {s : Mask} (hs : s ∈ masks (layout t)) :
    (masks (layout t))[index s]? = some s := by
  induction t generalizing s with
  | zero =>
    have h : s = [] := by simpa [layout,masks] using hs
    subst s
    rfl
  | succ t ih =>
    rw [layout_succ,masks,List.mem_append] at hs
    rw [layout_succ,masks]
    rcases hs with h | h
    · have e := ih h
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp e
      rwa [List.getElem?_append_left lt]
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      rw [index,List.getElem?_append_right (by rw [size_masks]; omega),size_masks,
        Nat.add_sub_cancel_left,List.getElem?_map,ih hu]
      rfl

/-- Retain the old half and form a new high half from it. -/
def enumerate : Nat → Work (List Mask)
  | 0 => tick 4 [[]]
  | t+1 => do
    let low ← enumerate t
    tick (16 * (low.length + 1)) (low ++ low.map (t :: ·))

@[simp] theorem enumerate_val (t : Nat) : (enumerate t).val = masks (layout t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [enumerate,bind_val,tick_val,ih,layout_succ,masks]

theorem enumerate_cost (t : Nat) : (enumerate t).cost ≤ 32 * 2^t := by
  induction t with
  | zero => exact (by decide : 4 ≤ 32 * 2^0)
  | succ t ih =>
    simp only [enumerate,bind_cost,tick_cost,enumerate_val,size_masks,Nat.pow_succ]
    have h := Nat.one_le_pow t 2 (by decide)
    omega

def tab (t : Nat) (f : Mask → Work Nat) : Work Vec := do
  let domain ← enumerate t
  let row ← walk domain f
  tick (8 * (row.length+1)) row.toArray

theorem read_tab (t : Nat) (f : Mask → Work Nat) {s : Mask} (hs : s ∈ masks (layout t)) :
    read (tab t f).val s = (f s).val := by
  simp only [read,tab,bind_val,tick_val,walk_val,enumerate_val,List.getElem?_toArray,
    List.getElem?_map,at_index hs,Option.map_some,Option.getD_some]

theorem tab_bound (t : Nat) (f : Mask → Work Nat) {c : Nat}
    (h : ∀ s ∈ masks (layout t), (f s).cost ≤ c) :
    (tab t f).cost ≤ (c + 64*(t+1)^2)*2^t := by
  have a := walk_bound _ _ h
  rw [size_masks, Nat.mul_comm] at a
  have b := enumerate_cost t
  have d := Nat.one_le_pow t 2 (by decide)
  have e : 2^t ≤ (t+1)^2 * 2^t := Nat.le_mul_of_pos_left (2^t) (Nat.pow_pos (Nat.succ_pos t) (n := 2))
  simp only [tab,bind_cost,enumerate_val,walk_val,List.length_map,size_masks,tick_cost]
  rw [Nat.add_mul, Nat.mul_assoc 64]
  rw [Nat.add_mul] at a
  omega

end DualColoring.Uniform
