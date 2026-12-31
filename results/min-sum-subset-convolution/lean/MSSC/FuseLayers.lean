import MSSC.KronIndex
import MSSC.KronGrid

/-! A binary suffix is split into blocks of b coordinates. On the
matching weight layers, a union has no repeated coordinates. -/
namespace MSSC.Kron

variable {b n : Nat} {x y z : Word (2^b) n}

def bit (x : Word (2^b) n) (i : Fin n) (j : Fin b) : Fin 2 :=
  unindex (x i) j

def suffixWeight (x : Word (2^b) n) : Nat :=
  tally n (fun i => tally b (fun j => (bit x i j).val))

def suffixUnion (x y z : Word (2^b) n) : Prop :=
  ∀ i j, max (bit x i j).val (bit y i j).val = (bit z i j).val

def suffixDisjoint (x y z : Word (2^b) n) : Prop :=
  ∀ i j, (bit x i j).val + (bit y i j).val = (bit z i j).val

theorem tally_add (n : Nat) (f g : Fin n → Nat) :
    tally n (fun i => f i + g i) = tally n f + tally n g := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have tail := ih (fun i => f i.succ) (fun i => g i.succ)
    unfold tally at *
    simp only [List.ofFn_succ,List.sum_cons]
    omega

theorem tally_mono {f g : Fin n → Nat} (le : ∀ i, f i ≤ g i) :
    tally n f ≤ tally n g := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have tail := ih (f:=fun i => f i.succ) (g:=fun i => g i.succ) (fun i => le _)
    unfold tally at *
    simp only [List.ofFn_succ,List.sum_cons]
    exact Nat.add_le_add (le 0) tail

theorem tally_eq_of_le {f g : Fin n → Nat} (le : ∀ i, f i ≤ g i)
    (eq : tally n f = tally n g) : ∀ i, f i = g i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    have first := le 0
    have tail (i : Fin n) := le i.succ
    have bound := tally_mono (f:=fun i : Fin n => f i.succ) (g:=fun i => g i.succ) tail
    unfold tally at eq bound
    simp only [List.ofFn_succ,List.sum_cons] at eq
    intro i
    cases i using Fin.cases with
    | zero => omega
    | succ j =>
      exact ih (f:=fun i => f i.succ) (g:=fun i => g i.succ) tail (by unfold tally; omega) j

theorem suffixDisjoint.weight (h : suffixDisjoint x y z) :
    suffixWeight z = suffixWeight x + suffixWeight y := by
  unfold suffixWeight
  unfold suffixDisjoint at h
  simp only [← h,tally_add]

theorem suffixDisjoint.union (h : suffixDisjoint x y z) : suffixUnion x y z := by
  intro i j
  have := h i j
  have := (bit z i j).isLt
  omega

theorem suffixUnion_iff (weight : suffixWeight z = suffixWeight x + suffixWeight y) :
    suffixUnion x y z ↔ suffixDisjoint x y z := by
  refine ⟨?_,suffixDisjoint.union⟩
  intro union
  have le (i : Fin n) (j : Fin b) :
      (bit z i j).val ≤ (bit x i j).val + (bit y i j).val := by
    rw [← union i j]
    omega
  unfold suffixWeight at weight
  rw [← tally_add] at weight
  have bound (i : Fin n) : tally b (fun j => (bit z i j).val) ≤
      tally b (fun j => (bit x i j).val) + tally b (fun j => (bit y i j).val) := by
    rw [← tally_add]
    exact tally_mono (le i)
  intro i j
  have eq := tally_eq_of_le bound weight i
  rw [← tally_add] at eq
  exact (tally_eq_of_le (le i) eq j).symm

end MSSC.Kron
