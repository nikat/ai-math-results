import MSSC.PackDictionary
import MSSC.PackAccess

/-! Compact any subsequence of an exponentially long interval.
Payloads are the original positions. Sorted order recovers the
canonical subsequence, including on an empty interval. -/
namespace MSSC.Edition2.Sort

def mark (w : Nat) (p : Nat → Bool) (i : Nat) := if p i then i else 2^w
def marked (n w : Nat) (p : Nat → Bool) := (List.range n).map (mark w p)

variable {n w : Nat} {p : Nat → Bool}

theorem mark_lt (size : n ≤ 2^w) (x : Nat) (mem : x ∈ marked n w p) : x < 2^(w+1) := by
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp mem
  have := List.mem_range.mp h
  have := Nat.two_pow_pos w
  rw [Nat.pow_succ,mark]
  split <;> omega

private theorem map_fix {xs : List Nat} {f : Nat → Nat} (e : ∀ i ∈ xs, f i = i) :
    xs.map f = xs := (List.map_congr_left (g:=id) e).trans (by simp)

theorem marked_eq (size : n ≤ 2^w) :
    lookup (marked n w p) 0 w = (List.range n).filter p := by
  rw [lookup,marked,List.filter_map,List.map_map]
  have agree : (List.range n).filter ((fun x => x / 2^w == 0) ∘ mark w p) =
      (List.range n).filter p := by
    apply List.filter_congr
    intro i hi
    have lt := Nat.lt_of_lt_of_le (List.mem_range.mp hi) size
    by_cases h : p i <;>
      simp [mark,h,Nat.div_eq_of_lt lt,Nat.div_self (Nat.two_pow_pos _)]
  rw [agree]
  apply map_fix
  intro i hi
  obtain ⟨t,u⟩ := List.mem_filter.mp hi
  have lt := Nat.lt_of_lt_of_le (List.mem_range.mp t) size
  simp [mark,u,Nat.mod_eq_of_lt lt]

theorem lookup_zero (w : Nat) {ys : List Nat} (ok : ys.Pairwise (· ≤ ·)) :
    (lookup ys 0 w).Pairwise (· ≤ ·) := by
  have eq : lookup ys 0 w = ys.filter (fun x => x / 2^w == 0) := by
    apply map_fix
    intro i hi
    have z := beq_iff_eq.mp (List.mem_filter.mp hi).2
    have lt := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mp (show i/2^w < 1 from z.symm ▸ Nat.zero_lt_one)
    rw [Nat.one_mul] at lt
    exact Nat.mod_eq_of_lt lt
  rw [eq]
  exact ok.filter _

theorem compact_eq {ys : List Nat} (size : n ≤ 2^w)
    (perm : (marked n w p).Perm ys) (sorted : ys.Pairwise (· ≤ ·)) :
    lookup ys 0 w = (List.range n).filter p := by
  have t := (lookup_perm perm 0 w).symm
  rw [marked_eq size] at t
  exact t.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) (lookup_zero w sorted)
    (List.pairwise_le_range.filter _)

end MSSC.Edition2.Sort
