import MSSC.PackColumns
import MSSC.PeakArray

/-!
For each colour, choose the array of part histograms with the most
placements at the prescribed per-chunk counts. Packing the three
columns preserves the product of their placement counts.
-/
namespace MSSC.Covering

def peakMargins (t : Triple) (qs : Shape) : List Triple :=
  packColumns (peakArray (column t 0) (qs.map fun q => q.count 0))
    (peakArray (column t 1) (qs.map fun q => q.count 1))
    (peakArray (column t 2) (qs.map fun q => q.count 2))

private theorem column_arrays_bound {qs : Shape} {n : Nat}
    (h : qs ∈ arrays (sqrtChunks n)) (i : Tint) :
    (arrays (qs.map fun q => q.count i)).length ≤ 2^chunkLoss n := by
  have sizes := arrays_sizes h
  have total : (qs.map fun q => q.count i).sum ≤ n := by
    have len : qs.flatten.length = n := by
      rw [List.length_flatten, sizes, sqrtChunks_sum]
    rw [← List.count_flatten]
    exact Nat.le_trans List.count_le_length (Nat.le_of_eq len)
  have len : (qs.map fun q => q.count i).length ≤ n.sqrt+1 := by
    rw [List.length_map, ← List.length_map (f := List.length), sizes]
    exact sqrtChunks_length n
  have base : n+1 ≤ 2^(n.log2+1) := Nat.lt_log2_self
  rw [arrays_length]
  apply Nat.le_trans (histogram_product_bound _ n total)
  calc
    _ ≤ ((n+1)^2)^(n.sqrt+1) := Nat.pow_le_pow_right (Nat.pow_pos (Nat.succ_pos _)) len
    _ ≤ ((2^(n.log2+1))^2)^(n.sqrt+1) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left base 2) _
    _ = 2^chunkLoss n := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, chunkLoss]
      congr 1
      ac_rfl

private theorem peak_column {t : Triple} {qs : Shape} {n : Nat}
    (h : qs ∈ candidates t (sqrtChunks n)) (i : Tint) :
    let ls := qs.map fun q => q.count i
    let xs := peakArray (column t i) ls
    xs.map List.length = ls ∧ xs.flatten.Perm (column t i) ∧
      classCount (column t i) ≤ 2^chunkLoss n * partCount xs := by
  obtain ⟨mem,perm⟩ := mem_candidates.mp h
  have total : (qs.map fun q => q.count i).sum = (column t i).length := by
    rw [← List.count_flatten, perm.count_eq, column_length]
  obtain ⟨len,p,bound⟩ := peakArray_spec total
  exact ⟨len,p,Nat.le_trans bound (Nat.mul_le_mul_right _ (column_arrays_bound mem i))⟩

theorem peakMargins_spec {t : Triple} {qs : Shape} {n : Nat}
    (h : qs ∈ candidates t (sqrtChunks n)) :
    let ts := peakMargins t qs
    FitsChunks ts qs ∧ (mergeParts ts).1.Perm t.1 ∧
    (mergeParts ts).2.1.Perm t.2.1 ∧ (mergeParts ts).2.2.Perm t.2.2 ∧
    pieces (dual t) ≤ (2^chunkLoss n)^3 * (ts.map (fun s => pieces (dual s))).prod := by
  obtain ⟨hx,ax,bx⟩ := peak_column h 0
  obtain ⟨hy,ay,by'⟩ := peak_column h 1
  obtain ⟨hz,az,bz⟩ := peak_column h 2
  obtain ⟨fit,a,b,c,prod⟩ := packColumns_spec (qs := qs) (t := t) hx hy hz ax ay az
  refine ⟨fit,a,b,c,?_⟩
  unfold peakMargins
  rw [prod]
  change classCount (column t 0) * (classCount (column t 1) * (classCount (column t 2) * 1)) ≤ _
  rw [Nat.mul_one]
  apply Nat.le_trans (Nat.mul_le_mul bx (Nat.mul_le_mul by' bz))
  apply Nat.le_of_eq
  rw [Nat.pow_succ _ 2, Nat.pow_two]
  ac_rfl

end MSSC.Covering
