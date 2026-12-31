import MSSC.CyclicPad

/-! Scatter the digit outputs to a single residue array. Each word
performs one addition, including those that represent the same integer
in different ways. The final divisions are exact. -/
namespace MSSC.Cyclic
open Kron
variable {r d Q : Nat}

def outputWords (r d : Nat) : List (Word (size r) d) :=
  List.ofFn (fun i : Fin ((size r)^d) => unindex i)

theorem outputWords_length (r d : Nat) : (outputWords r d).length = (size r)^d := by
  rw [outputWords,List.length_ofFn]

private theorem outputWords_sum (g : Word (size r) d → Int) :
    ((outputWords r d).map g).sum = sum (size r) d g := by
  rw [sum_all,outputWords,List.map_ofFn]
  rfl

def addAt (pos : 0 < Q) (a : Grid (size r) d)
    (v : Vector Int Q) (z : Word (size r) d) : Vector Int Q :=
  let i := value r z % Q
  have hi : i < Q := Nat.mod_lt _ pos
  v.set i (v[i] + read (size r) d a z)

theorem addAt_get (pos : 0 < Q) (a : Grid (size r) d) (v : Vector Int Q)
    (z : Word (size r) d) (k : Fin Q) :
    (addAt pos a v z)[k.val] = v[k.val] + read (size r) d a z * residue r k z := by
  unfold addAt residue
  rw [Vector.getElem_set]
  split
  next eq => simp [eq]
  next => simp

theorem fold_get (pos : 0 < Q) (a : Grid (size r) d)
    (xs : List (Word (size r) d)) (v : Vector Int Q) (k : Fin Q) :
    (xs.foldl (addAt pos a) v)[k.val] =
      v[k.val] + (xs.map (fun z => read (size r) d a z * residue r k z)).sum := by
  induction xs generalizing v with
  | nil => simp
  | cons z xs ih =>
    rw [List.foldl_cons,ih,addAt_get,List.map_cons,List.sum_cons,Int.add_assoc]

def scatter (pos : 0 < Q) (a : Grid (size r) d) : Vector Int Q :=
  (outputWords r d).foldl (addAt pos a) (Vector.replicate Q 0)

theorem scatter_get (pos : 0 < Q) (a : Grid (size r) d) (k : Fin Q) :
    (scatter pos a)[k.val] =
      sum (size r) d (fun z => read (size r) d a z * residue r k z) := by
  rw [scatter,fold_get,Vector.getElem_replicate,Int.zero_add,outputWords_sum]

theorem scatter_exact (pos : 0 < Q) (h : Q ≤ r^d) (f g : Fin Q → Int) (k : Fin Q) :
    (scatter pos (transformed r d f g).1)[k.val] =
      (scale (degree r))^d * convolution f g k := by
  rw [scatter_get,residue_sum h]

/-- Materialize the entire cyclic product. The chosen power r^d must
cover the modulus for the zero padding to preserve every input. -/
def convolve (r d : Nat) (pos : 0 < Q) (f g : Fin Q → Int) : Vector Int Q :=
  let h := scatter pos (transformed r d f g).1
  let divisor := (scale (degree r))^d
  h.map (fun x => x / divisor)

theorem convolve_correct (pos : 0 < Q) (h : Q ≤ r^d) (f g : Fin Q → Int) (k : Fin Q) :
    (convolve r d pos f g)[k.val] = convolution f g k := by
  unfold convolve
  rw [Vector.getElem_map,scatter_exact pos h]
  exact Int.mul_ediv_cancel_left _ (Int.ne_of_gt (Int.pow_pos (scale_pos _)))

end MSSC.Cyclic
