import MSSC.PackSortFixed

/-! A pass appends the matching records to a buffer. When a key
is skipped we write it to its own input cell. This allows one common
bound for both outcomes and does not touch unused memory. -/
namespace MSSC.Edition2.Sort
open RAM RAM.Flow

def buffer (m : Mem) (b n : Nat) (ys : List Nat) :=
  write (lay m (b+n) ys) (b+2*n) (↑ys.length)

def scan (xs ys : List Nat) (bit side j : Nat) :=
  ys ++ (xs.take j).filter (keep bit side)

theorem input {m : Mem} {b : Nat} {xs : List Nat} (live : Stored m b xs)
    (ys : List Nat) : Stored (buffer m b xs.length ys) b xs := by
  intro j hj
  rw [buffer,write_other (by omega),out_lay _ _ _ _ (by omega)]
  exact live j hj

theorem skip {m : Mem} {b : Nat} {xs : List Nat} (live : Stored m b xs)
    (ys : List Nat) {j : Nat} (hj : j < xs.length) :
    write (buffer m b xs.length ys) (b+j) (↑xs[j]) = buffer m b xs.length ys := by
  funext a
  by_cases h : a = b+j
  · simp [write,h, input live ys j hj]
  · exact write_other h _ _

theorem extend {m : Mem} {b n : Nat} {ys : List Nat} (x : Nat) :
    write (write (buffer m b n ys) (b+n+ys.length) (↑x)) (b+2*n) (↑(ys.length+1 : Nat)) =
    buffer m b n (ys++[x]) := by
  unfold buffer
  rw [← lay_append]
  funext a
  by_cases h : a = b+2*n
  · simp [write,h]
  · simp [write,h]

theorem scan_step {m : Mem} {b : Nat} {xs : List Nat} (live : Stored m b xs)
    (ys : List Nat) (bit side j : Nat) (hj : j < xs.length) :
    let w := scan xs ys bit side j
    let hit := xs[j] / 2^bit % 2 = side
    write (write (buffer m b xs.length w)
      (if hit then b+xs.length+w.length else b+j) (↑xs[j])) (b+2*xs.length)
      (↑(if hit then w.length+1 else w.length : Nat)) =
    buffer m b xs.length (scan xs ys bit side (j+1)) := by
  dsimp only
  rw [scan,scan,List.take_succ_eq_append_getElem hj,List.filter_append]
  by_cases h : xs[j] / 2^bit % 2 = side
  · rw [ite_eq_left h,ite_eq_left h]
    have he : [xs[j]].filter (keep bit side) = [xs[j]] := by simp [keep,h]
    rw [he,← List.append_assoc]
    exact extend _
  · rw [ite_eq_right h,ite_eq_right h,skip live _ hj]
    have he : [xs[j]].filter (keep bit side) = [] := by simp [keep,h]
    rw [he,List.append_nil]
    funext a
    simp only [buffer,write]
    split <;> rfl

theorem scan_bound {xs ys : List Nat} {bit side : Nat}
    (space : (ys ++ xs.filter (keep bit side)).length ≤ xs.length) (j : Nat) :
    (scan xs ys bit side j).length ≤ xs.length := by
  simp only [scan,List.length_append] at space ⊢
  exact Nat.le_trans (Nat.add_le_add_left (((List.take_sublist j xs).filter _).length_le) _) space

end MSSC.Edition2.Sort
