import MSSC.FlowBase

/-! Stable binary sorting of unsigned keys with signed payloads. Each
pass orders one more low bit, preserving the order inside both parts. -/
namespace MSSC.RAM.Flow.OrderK

abbrev Entry := Nat × Int

def select (D v : Nat) (xs : List Entry) :=
  xs.filter (fun e => decide (e.1 / D % 2 = v))

def partition (D : Nat) (xs : List Entry) := select D 0 xs ++ select D 1 xs

def arrange (xs : List Entry) : Nat → List Entry
  | 0 => xs
  | k+1 => partition (2^k) (arrange xs k)

theorem mem_select {D v : Nat} {xs : List Entry} {e : Entry} :
    e ∈ select D v xs ↔ e ∈ xs ∧ e.1 / D % 2 = v := by
  simp [select]

theorem partition_perm (D : Nat) (xs : List Entry) : (partition D xs).Perm xs := by
  have flip : (fun e : Entry => decide (e.1 / D % 2 = 1)) =
      (fun e : Entry => !decide (e.1 / D % 2 = 0)) := by
    funext e
    rcases Nat.mod_two_eq_zero_or_one (e.1 / D) with h | h <;> simp [h]
  unfold partition select
  rw [flip]
  exact List.filter_append_perm _ _

theorem arrange_perm (xs : List Entry) (k : Nat) : (arrange xs k).Perm xs := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact (partition_perm _ _).trans ih

theorem partition_sorted {D : Nat} {xs : List Entry} (pos : 0 < D)
    (sorted : xs.Pairwise (fun x y => x.1 % D ≤ y.1 % D)) :
    (partition D xs).Pairwise (fun x y => x.1 % (D*2) ≤ y.1 % (D*2)) := by
  have part (v : Nat) :
      (select D v xs).Pairwise (fun x y => x.1 % (D*2) ≤ y.1 % (D*2)) := by
    have sub : (select D v xs).Pairwise (fun x y => x.1 % D ≤ y.1 % D) :=
      sorted.filter _
    apply sub.imp_of_mem
    intro x y hx hy h
    rw [Nat.mod_mul,Nat.mod_mul (x:=y.1),(mem_select.mp hx).2,(mem_select.mp hy).2]
    exact Nat.add_le_add_right h _
  refine List.pairwise_append.mpr ⟨part 0,part 1,?_⟩
  intro x hx y hy
  rw [Nat.mod_mul,Nat.mod_mul (x:=y.1),(mem_select.mp hx).2,(mem_select.mp hy).2,
    Nat.mul_zero,Nat.mul_one]
  have := Nat.mod_lt x.1 pos
  omega

theorem arrange_sorted_mod (xs : List Entry) (k : Nat) :
    (arrange xs k).Pairwise (fun x y => x.1 % 2^k ≤ y.1 % 2^k) := by
  induction k with
  | zero =>
    apply List.pairwise_iff_getElem.mpr
    intros
    simp [Nat.mod_one]
  | succ k ih =>
    rw [arrange,Nat.pow_succ]
    exact partition_sorted (Nat.two_pow_pos _) ih

theorem arrange_sorted {xs : List Entry} {k : Nat} (bound : ∀ x ∈ xs, x.1 < 2^k) :
    (arrange xs k).Pairwise (fun x y => x.1 ≤ y.1) := by
  apply (arrange_sorted_mod xs k).imp_of_mem
  intro x y hx hy h
  have eq (e : Entry) (he : e ∈ arrange xs k) : e.1 % 2^k = e.1 :=
    Nat.mod_eq_of_lt (bound e ((arrange_perm xs k).mem_iff.mp he))
  rwa [eq x hx,eq y hy] at h

private theorem select_key (D v key : Nat) (xs : List Entry) :
    (select D v xs).filter (fun e => decide (e.1 = key)) =
      if key / D % 2 = v then xs.filter (fun e => decide (e.1 = key)) else [] := by
  rw [select,List.filter_filter]
  split
  · rename_i h
    apply List.filter_congr
    intro x _
    by_cases eq : x.1 = key <;> simp [eq,h]
  · rename_i h
    apply List.filter_eq_nil_iff.mpr
    intro x _
    by_cases eq : x.1 = key <;> simp [eq,h]

theorem partition_stable (D : Nat) (xs : List Entry) (key : Nat) :
    (partition D xs).filter (fun e => decide (e.1 = key)) =
      xs.filter (fun e => decide (e.1 = key)) := by
  rw [partition,List.filter_append,select_key,select_key]
  rcases Nat.mod_two_eq_zero_or_one (key/D) with h | h <;> simp [h]

theorem arrange_stable (xs : List Entry) (k key : Nat) :
    (arrange xs k).filter (fun e => decide (e.1 = key)) =
      xs.filter (fun e => decide (e.1 = key)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [arrange,partition_stable,ih]

end MSSC.RAM.Flow.OrderK
