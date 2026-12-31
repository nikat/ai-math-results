import MSSC.FoldScatterLoop
import MSSC.CyclicWidth

/-! A uniform RAM scatter for the cyclic transform. The two arrays may
be in either order. The key width controls the index calculation, and
the independent value width bounds the rows and every partial sum. -/
namespace MSSC.RAM.Flow.FoldK

open Kron Cyclic

def scatterCmd (r : Nat) : Cmd :=
  .seq (.op (.literal 30 0))
  (.seq (.op (.add 10 28 2)) (scatterLoop r))

def scatterCost (r d : Nat) : Nat := (size r)^d*(10*d+22)+3

variable {r d k Q H W s y w : Nat} {m : Mem}

theorem scatter_grid_eval {a : Grid (size r) d} (pos : 0 < Q) (radix : 0 < r)
    (reg : ScatterRegs m d Q s y) (count : m 28 = ↑((size r)^d : Nat))
    (far : 64 ≤ s) (far' : 64 ≤ y) (sep : s+(size r)^d ≤ y ∨ y+Q ≤ s)
    (last : Addr H W (s+(size r)^d)) (last' : Addr H W (y+Q))
    (dim : size r ≤ 2^k) (fits : Q ≤ 2^k) (bits : 4*k*(d+1)+d+20 ≤ W)
    (rows : ∀ z, Data W (read (size r) d a z))
    (sums : ∀ us : List (Word (size r) d), us.Sublist (outputWords r d) →
      ∀ i : Fin Q, Data W ((partialSums pos a us)[i.val]))
    (source : ∀ z, m (s+(index z).val) = read (size r) d a z)
    (clear : ∀ i : Fin Q, m (y+i.val) = 0) :
    ∃ t, Eval H W (scatterCmd r) m t (scatterCost r d) ∧
      (∀ i : Fin Q, t (y+i.val) = (scatter pos a)[i.val]) ∧
      (∀ j, scatterKeep j → (j < y ∨ y+Q ≤ j) → t j = m j) := by
  let v := write m 30 0
  let u := write v 10 (↑((size r)^d : Nat))
  have e₁ : Eval H W (.op (.literal 30 0)) m v 1 :=
    .op (.literal (last.down (by omega)) (last.down (j:=0) (by omega)).data)
  have e₂ := Eval.binary .add (m:=v) (last.down (j:=10) (by omega))
    (last.down (j:=28) (by omega)) (last.down (j:=2) (by omega))
    (last.down (j:=(size r)^d) (by omega)).data
    (by simp [Bin.apply,v,write,count,reg.zero])
  have frame (j : Nat) (hj : scatterKeep j) : u j = m j := by
    unfold scatterKeep at hj
    simp [u,v,write,show j ≠ 10 by omega,show j ≠ 30 by omega]
  have ur : ScatterRegs u d Q s y := reg.frame (fun j hj _ => frame j hj)
  have cnt : u 10 = ↑(outputWords r d).length := by rw [outputWords_length]; exact write_same ..
  have idx : u 30 = ↑([] : List (Word (size r) d)).length := by simp [u,v,write]
  have src (z : Word (size r) d) : u (s+(index z).val) = read (size r) d a z :=
    (frame _ (by unfold scatterKeep; omega)).trans (source z)
  have dest (i : Fin Q) : u (y+i.val) = (partialSums pos a [])[i.val] := by
    rw [frame _ (by unfold scatterKeep; omega),clear]
    simp [partialSums]
  obtain ⟨t,loop,ans,rest⟩ := scatterLoop_eval pos radix far far' sep last last' dim fits
    bits rows sums (List.nil_append _) ur cnt idx src dest
  rw [outputWords_length] at loop
  refine ⟨t,?_,ans,fun j hj out => (rest j hj out).trans (frame j hj)⟩
  rw [scatterCost,show (size r)^d*(10*d+22)+3 = 1+(1+((size r)^d*(10*d+22)+1)) by omega]
  exact e₁.seq (e₂.seq loop)

theorem scatter_eval {f g : Fin Q → Int} (pos : 0 < Q) (radix : 0 < r)
    (zero : m 2 = 0) (one : m 3 = 1) (src : m 26 = s) (dst : m 27 = y)
    (count : m 28 = ↑((size r)^d : Nat)) (digits : m 31 = d) (modulus : m 32 = Q)
    (far : 64 ≤ s) (far' : 64 ≤ y) (sep : s+(size r)^d ≤ y ∨ y+Q ≤ s)
    (last : Addr H W (s+(size r)^d)) (last' : Addr H W (y+Q))
    (dim : size r ≤ 2^k) (fits : Q ≤ 2^k) (bits : 4*k*(d+1)+d+20 ≤ W)
    (width : exponent r d w + 2 ≤ W)
    (hf : ∀ i, (f i).natAbs ≤ 2^w) (hg : ∀ i, (g i).natAbs ≤ 2^w)
    (source : ∀ z, m (s+(index z).val) = read (size r) d (transformed r d f g).1 z)
    (clear : ∀ i : Fin Q, m (y+i.val) = 0) :
    ∃ t, Eval H W (scatterCmd r) m t (scatterCost r d) ∧
      (∀ i : Fin Q, t (y+i.val) = (scatter pos (transformed r d f g).1)[i.val]) ∧
      (∀ j, scatterKeep j → (j < y ∨ y+Q ≤ j) → t j = m j) := by
  apply scatter_grid_eval pos radix ⟨zero,one,src,dst,digits,modulus⟩ count far far' sep
    last last' dim fits bits _ _ source clear
  · intro z
    apply Nat.le_trans (width_of_pow ((Cyclic.execute_safe r d hf hg).output z))
    unfold exponent at width
    rw [Nat.mul_assoc 7] at width
    rw [Nat.mul_assoc 6]
    omega
  · intro us sub i
    exact Nat.le_trans (width_of_pow (Cyclic.scatter_bound pos hf hg sub i)) width

end MSSC.RAM.Flow.FoldK
