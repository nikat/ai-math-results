import MSSC.PackSortDeposit

/-! One stable partition consists of two scans of the same input.
The second scan starts with all the zeros already in the buffer. -/
namespace MSSC.Edition2.Sort
open RAM RAM.Flow
variable {I : Type} {S : Scope I} {b bit width : I → Nat} {xs : I → List Nat}

theorem sweep (side : Nat) (ys : I → List Nat)
    (base : Fixed S b) (size : Fixed S (fun i => (xs i).length))
    (digit : Fixed S bit) (num : Poly S.n bit)
    (cap : Poly S.n width) (room : ∀ i, b i + 2*(xs i).length+1 ≤ S.h i)
    (live : ∀ i, Stored (S.data i) (b i) (xs i))
    (bound : ∀ i x, x ∈ xs i → x < 2^width i)
    (space : ∀ i, ((ys i) ++ (xs i).filter (keep (bit i) side)).length ≤ (xs i).length) :
    Write (S.update (fun i => buffer (S.data i) (b i) (xs i).length (ys i)))
      (fun i => buffer (S.data i) (b i) (xs i).length
        (ys i ++ (xs i).filter (keep (bit i) side))) (fun i => (xs i).length) := by
  let n := fun i => (xs i).length
  let init := fun i => buffer (S.data i) (b i) (n i) (ys i)
  let sofar := fun i j => scan (xs i) (ys i) (bit i) side j
  let d := fun i j => buffer (S.data i) (b i) (n i) (sofar i j)
  have start (i : I) : d i 0 = (S.update init).data i := by
    change d i 0 = init i
    simp [d,sofar,scan,init]
  have count := (size.update init).get
  have step : Write ((S.update init).within n d)
      (fun a => d a.1 (a.2.val+1)) (fun _ => 0) := by
    have one := place (xs:=fun a : Cursor n => xs a.1)
      (ws:=fun a => sofar a.1 a.2.val) side ((base.update init).within n d)
      ((size.update init).within n d) (Read.at_index count d)
      (((digit.update init).within n d).get) (num.pre Sigma.fst)
      (cap.pre Sigma.fst) (fun i => room i.1)
      (fun i => input (live i.1) _) (fun i => bound i.1)
      (fun i => i.2.isLt) (fun i => write_same ..)
      (fun i => scan_bound (space i.1) _)
    exact one.congr fun i => scan_step (live i.1) (ys i.1) (bit i.1) side _ i.2.isLt
  have pass := Write.repeatFixed (T:=fun _ => 0) count start step
  exact (pass.mono fun _ => by simp).congr fun i => by simp [d,sofar,scan,n]

theorem partition (base : Fixed S b) (size : Fixed S (fun i => (xs i).length))
    (digit : Fixed S bit) (num : Poly S.n bit)
    (cap : Poly S.n width) (room : ∀ i, b i + 2*(xs i).length+1 ≤ S.h i)
    (live : ∀ i, Stored (S.data i) (b i) (xs i))
    (bound : ∀ i x, x ∈ xs i → x < 2^width i) :
    Write S (fun i => buffer (S.data i) (b i) (xs i).length (part (xs i) (bit i)))
      (fun i => (xs i).length) := by
  let zeros := fun i => (xs i).filter (keep (bit i) 0)
  have init : Write S (fun i => buffer (S.data i) (b i) (xs i).length [])
      (fun i => (xs i).length) := by
    have w := (base.get.add ((Reads.const _ 2).mul size.get)).store
      (fun i => room i) (.literal _ 0)
    refine (w.mono fun i => Nat.zero_le _).congr ?_
    intro i
    funext a
    simp [buffer,write,lay,region,show ¬ (b i + (xs i).length ≤ a ∧
      a < b i + (xs i).length) by omega]
  have first := sweep 0 (fun _ => []) base size digit num cap room live bound fun i =>
    by simpa using (List.length_filter_le (keep (bit i) 0) (xs i))
  have a : Write S (fun i => buffer (S.data i) (b i) (xs i).length (zeros i))
      (fun i => (xs i).length) := init.comp (first.congr fun _ => by rw [List.nil_append])
  exact a.comp (sweep 1 zeros base size digit num cap room live bound
    fun i => Nat.le_of_eq (length_part _ _))

end MSSC.Edition2.Sort
