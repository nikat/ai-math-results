import MSSC.PackSortCopy

/-! Linear scans per bit. The number of bits must be polynomial
in the input parameter, but the number of items need not be. -/
namespace MSSC.Edition2.Sort
open RAM RAM.Flow

def work (m : Mem) (b : Nat) (xs : List Nat) : Nat → Mem
  | 0 => m
  | k+1 => round (work m b xs k) b (arrange xs (k+1))

theorem live_work {m : Mem} {b : Nat} {xs : List Nat} (live : Stored m b xs) (k : Nat) :
    Stored (work m b xs k) b (arrange xs k) := by
  cases k with
  | zero => simpa [start,work] using live
  | succ k => exact in_lay _ _ _

theorem frame (m : Mem) (b : Nat) (xs : List Nat) (k j : Nat)
    (hj : j < b ∨ b + 2*xs.length+1 ≤ j) : work m b xs k j = m j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [work,outside]
    · exact ih
    · rwa [← (perm xs (k+1)).length_eq]

variable {I : Type} {S : Scope I} {base width : I → Nat} {xs : I → List Nat}

theorem run (addr : Fixed S base) (count : Fixed S (fun i => (xs i).length))
    (bits : Reads S width) (cap : Poly S.n width)
    (bound : ∀ i x, x ∈ xs i → x < 2^width i)
    (room : ∀ i, base i + 2*(xs i).length+1 ≤ S.h i)
    (live : ∀ i, Stored (S.data i) (base i) (xs i)) :
    Write S (fun i => work (S.data i) (base i) (xs i) (width i))
      (fun i => (xs i).length) := by
  let d := fun i => work (S.data i) (base i) (xs i)
  let ys := fun j : Cursor width => arrange (xs j.1) j.2.val
  have len (j : Cursor width) : (ys j).length = (xs j.1).length :=
    (perm _ _).length_eq.symm
  have it : Write (S.within width d)
      (fun j => d j.1 (j.2.val+1)) (fun j => (xs j.1).length) := by
    have size : Fixed (S.within width d) (fun j => (ys j).length) := by
      simp only [len]
      exact count.within _ _
    have one := pass (xs:=ys) (addr.within width d) size (fixed_index bits d)
      ((cap.pre Sigma.fst).le (fun i => Nat.le_of_lt i.2.isLt))
      (cap.pre Sigma.fst) (fun i => by rw [len]; exact room i.1)
      (fun i => live_work (live i.1) i.2.val)
      (fun i x hx => bound i.1 x ((perm _ _).mem_iff.mpr hx))
    simp only [len] at one
    exact one.congr (fun i => by simp only [d,work,step]; rfl)
  have act := Write.repeatFixed (T:=fun i => (xs i).length) bits
    (show ∀ i, d i 0 = S.data i from fun _ => rfl) it
  exact act.reprice cap (fun i => Nat.le_of_eq (Nat.mul_comm ..))

theorem program (addr : Reads S base) (bits : Reads S width)
    (count : Reads S (fun i => (xs i).length)) (cap : Poly S.n width)
    (bound : ∀ i x, x ∈ xs i → x < 2^width i)
    (room : ∀ i, base i + 2*(xs i).length+1 ≤ S.h i)
    (live : ∀ i, Stored (S.data i) (base i) (xs i)) :
    ∃ (ys : I → List Nat) (mem : I → Mem), Write S mem (fun i => (xs i).length) ∧
      ∀ i, (xs i).Perm (ys i) ∧ (ys i).Pairwise (· ≤ ·) ∧
        Stored (mem i) (base i) (ys i) ∧
        ∀ j, j < base i ∨ base i+2*(xs i).length+1 ≤ j → mem i j = S.data i j := by
  let b := fun i => (↑(base i) : Int)
  let n := fun i => (↑(xs i).length : Int)
  refine ⟨fun i => arrange (xs i) (width i),
    fun i => work (S.data i) (base i) (xs i) (width i),?_,?_⟩
  · exact borrow addr (borrow (count.bind b)
      (run ((freeze addr).bind n) (freeze (count.bind b))
        ((bits.bind b).bind n) cap bound room live))
  · exact fun i => ⟨perm _ _,sorted (bound i),live_work (live i) _,frame _ _ _ _⟩

end MSSC.Edition2.Sort
