import MSSC.PackSortPass

/-! Return the partition to the input area. Only the specified
two arrays and one counter may change. -/
namespace MSSC.Edition2.Sort
open RAM RAM.Flow
variable {I : Type} {S : Scope I} {b bit width : I → Nat} {xs : I → List Nat}

def round (m : Mem) (b : Nat) (ys : List Nat) : Mem :=
  lay (buffer m b ys.length ys) b ys

theorem outside {b j : Nat} (m : Mem) (ys : List Nat)
    (hj : j < b ∨ b+2*ys.length+1 ≤ j) : round m b ys j = m j := by
  unfold round
  rw [out_lay _ _ _ _ (by omega),buffer,write_other (by omega),out_lay _ _ _ _ (by omega)]

theorem back (base : Fixed S b) (size : Fixed S (fun i => (xs i).length))
    (cap : Poly S.n width) (room : ∀ i, b i + 2*(xs i).length+1 ≤ S.h i)
    (bound : ∀ i x, x ∈ xs i → x < 2^width i) :
    Write (S.update (fun i => buffer (S.data i) (b i) (xs i).length (xs i)))
      (fun i => round (S.data i) (b i) (xs i)) (fun i => (xs i).length) := by
  let n := fun i => (xs i).length
  let f := fun i => val (xs i)
  let d := fun i => buffer (S.data i) (b i) (n i) (xs i)
  let a := block (S.update d) b f
  have count := (size.update d).get
  have first := ((base.update d).within n a).get
  have addr := first.add ((size.update d).within n a).get
  have item : Read (fillScope (S.update d) b n f) (fun j => f j.1 j.2.val) := by
    have ok (j : Cursor n) : b j.1 + n j.1 + (xs j.1).length ≤ S.h j.1 := by
      have := room j.1
      unfold n
      omega
    have same (j : Cursor n) :
        Stored (a j.1 j.2.val) (b j.1 + n j.1) (xs j.1) := by
      intro u hu
      have := j.2.isLt
      change region (d j.1) _ _ _ _ = _
      rw [region,ite_eq_right (by omega)]
      unfold d buffer
      have ul : u < n j.1 := hu
      rw [write_other (by omega)]
      exact in_lay _ _ _ u hu
    have keys := read_key addr (Read.at_index count a) (cap.pre Sigma.fst) ok same
      (fun j => bound j.1) (fun j => j.2.isLt)
    exact Read.congr keys fun i => by
      have lt : i.2.val < (xs i.1).length := i.2.isLt
      simp [f,val,List.getElem?_eq_getElem lt]
  exact Write.fill count first item (fun i => by change b i + (xs i).length ≤ S.h i; have := room i; omega)

theorem pass (base : Fixed S b) (size : Fixed S (fun i => (xs i).length))
    (digit : Fixed S bit) (num : Poly S.n bit)
    (cap : Poly S.n width) (room : ∀ i, b i + 2*(xs i).length+1 ≤ S.h i)
    (live : ∀ i, Stored (S.data i) (b i) (xs i))
    (bound : ∀ i x, x ∈ xs i → x < 2^width i) :
    Write S (fun i => round (S.data i) (b i) (part (xs i) (bit i)))
      (fun i => (xs i).length) := by
  let ys := fun i => part (xs i) (bit i)
  have eq : (fun i => (ys i).length) = fun i => (xs i).length :=
    funext fun i => length_part _ _
  have cap' (i : I) (x : Nat) (hx : x ∈ ys i) : x < 2^width i := by
    apply bound
    rcases List.mem_append.mp hx with h | h <;> exact (List.mem_filter.mp h).1
  have endpass := back (xs:=ys) base (by rw [eq]; exact size) cap
    (fun i => by rw [show (ys i).length = _ from length_part _ _]; exact room i) cap'
  simp only [ys,length_part] at endpass
  exact (partition base size digit num cap room live bound).comp endpass

end MSSC.Edition2.Sort
