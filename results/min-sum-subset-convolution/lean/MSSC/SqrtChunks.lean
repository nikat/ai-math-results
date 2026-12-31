import MSSC.TypeIndex
import MSSC.Schedule

/-!
Chunk sizes and the raw number of histogram arrays before imposing global
totals. Keeping the final remainder even when it is zero is harmless since
the empty chunk contributes the single empty histogram.
-/
namespace MSSC.Covering

def chunks (n t : Nat) : List Nat :=
  List.replicate (n/t) t ++ [n%t]

theorem chunks_sum (n t : Nat) : (chunks n t).sum = n := by
  rw [chunks, List.sum_append, List.sum_replicate_nat, List.sum_cons,
    List.sum_nil, Nat.add_zero, Nat.mul_comm, Nat.div_add_mod]

theorem chunks_length (n t : Nat) : (chunks n t).length = n/t+1 := by
  simp [chunks]

theorem chunks_bound {n t l : Nat} (ht : 0 < t) (mem : l ∈ chunks n t) : l ≤ t := by
  rcases List.mem_append.mp mem with h|h
  · exact Nat.le_of_eq (List.mem_replicate.mp h).2
  · rw [List.mem_singleton.mp h]
    exact Nat.le_of_lt (Nat.mod_lt n ht)

def sqrtChunks (n : Nat) := chunks n (n.sqrt+1)

theorem sqrtChunks_sum (n : Nat) : (sqrtChunks n).sum = n :=
  chunks_sum n _

theorem sqrtChunks_bound {n l : Nat} (mem : l ∈ sqrtChunks n) : l ≤ n.sqrt+1 :=
  chunks_bound (Nat.succ_pos _) mem

theorem sqrtChunks_length (n : Nat) : (sqrtChunks n).length ≤ n.sqrt+1 := by
  rw [sqrtChunks, chunks_length]
  have h : n/(n.sqrt+1) < n.sqrt+1 :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (Nat.lt_succ_sqrt n)
  omega

private theorem item_le_sum {xs : List Nat} {l : Nat} (h : l ∈ xs) : l ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with eq|m
    · rw [eq]; exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih m) (Nat.le_add_left _ _)

/-- A count valid for any list of chunk lengths summing to at most n.
There is no constraint on the final histogram or on the chunk sizes. -/
theorem histogram_product_bound (ls : List Nat) (n : Nat) (h : ls.sum ≤ n) :
    (ls.map fun l => (histograms l).length).prod ≤ ((n+1)^2)^ls.length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm _ ((n+1)^2)]
    have le := Nat.le_trans (item_le_sum List.mem_cons_self) h
    have tail : ls.sum ≤ n := Nat.le_trans (Nat.le_add_left _ l) h
    exact Nat.mul_le_mul
      (Nat.le_trans (histograms_length l) (Nat.pow_le_pow_left (Nat.succ_le_succ le) _))
      (ih tail)

def chunkLoss (n : Nat) := 2 * (n.sqrt+1) * (n.log2+1)

theorem chunkLoss_sublinear : Schedule.Sublinear chunkLoss :=
  Schedule.sqrtLogLoss 2

/-- All arrays of ternary histograms fit into the subexponential
preparation allowance, even before filtering by overall colour totals. -/
theorem sqrtChunks_product (n : Nat) :
    ((sqrtChunks n).map (fun l => (histograms l).length)).prod ≤ 2^(chunkLoss n) := by
  have total := histogram_product_bound (sqrtChunks n) n (Nat.le_of_eq (sqrtChunks_sum n))
  have base : n+1 ≤ 2^(n.log2+1) := Nat.lt_log2_self
  calc
    _ ≤ ((n+1)^2)^(sqrtChunks n).length := total
    _ ≤ ((n+1)^2)^(n.sqrt+1) :=
      Nat.pow_le_pow_right (Nat.pow_pos (Nat.succ_pos _)) (sqrtChunks_length n)
    _ ≤ ((2^(n.log2+1))^2)^(n.sqrt+1) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left base 2) _
    _ = 2^(chunkLoss n) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, chunkLoss]
      congr 1
      ac_rfl

#guard sqrtChunks 0 == [0]
#guard sqrtChunks 1 == [1]
#guard sqrtChunks 12 == [4,4,4,0]
#guard sqrtChunks 14 == [4,4,4,2]

end MSSC.Covering
