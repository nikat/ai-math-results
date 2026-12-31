import MSSC.FoldScatter
import MSSC.FoldDivide
import MSSC.FoldPad

/-! Finish a cyclic convolution by zeroing the destination, accumulating
transformed rows by residue and dividing by the common scale. -/
namespace MSSC.RAM.Flow.FoldK

open Kron Cyclic

private def setupFinish : Cmd :=
  .seq (.op (.add 28 48 2))
  (.seq (.op (.add 31 29 2))
  (.seq (.op (.add 32 46 2))
  (.seq (.op (.add 10 27 2))
        (.op (.add 11 46 2)))))

def finish (r : Nat) : Cmd :=
  .seq setupFinish (.seq clear (.seq (scatterCmd r) (divideCmd r)))

def finishCost (r d Q : Nat) : Nat := scatterCost r d + 4*d + 12*Q + 13

variable {r d k Q H W s y w : Nat} {m : Mem}

private theorem setupFinish_eval {N : Nat}
    (zero : m 2 = 0) (dst : m 27 = y) (count : m 48 = N)
    (digits : m 29 = d) (modulus : m 46 = Q) (far : 64 ≤ y)
    (len : Addr H W N) (last : Addr H W (y+Q)) (bits : d+2 ≤ W) :
    ∃ t, Eval H W setupFinish m t 5 ∧
      t 28 = N ∧ t 31 = d ∧ t 32 = Q ∧ t 10 = y ∧ t 11 = Q ∧
      (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 28 → j ≠ 31 → j ≠ 32 → t j = m j) := by
  have a₂ : Addr H W 2 := last.down (by omega)
  have a₄₆ : Addr H W 46 := last.down (by omega)
  have depth : Data W (d : Int) := Nat.le_trans
    (Nat.add_le_add_right (Nat.log2_le_self d) 2) bits
  have addr : Addr H W y := last.down (by omega)
  have size : Addr H W Q := last.down (by omega)
  let v₁ := write m 28 N
  let v₂ := write v₁ 31 d
  let v₃ := write v₂ 32 Q
  let v₄ := write v₃ 10 y
  have e₁ := Eval.binary .add (m:=m) (last.down (j:=28) (by omega))
    (last.down (j:=48) (by omega)) a₂ len.data (by simp [Bin.apply,count,zero])
  have e₂ := Eval.binary .add (m:=v₁) (last.down (j:=31) (by omega))
    (last.down (j:=29) (by omega)) a₂ depth (by simp [Bin.apply,v₁,write,digits,zero])
  have e₃ := Eval.binary .add (m:=v₂) (last.down (j:=32) (by omega))
    a₄₆ a₂ size.data (by simp [Bin.apply,v₂,v₁,write,modulus,zero])
  have e₄ := Eval.binary .add (m:=v₃) (last.down (j:=10) (by omega))
    (last.down (j:=27) (by omega)) a₂ addr.data
    (by simp [Bin.apply,v₃,v₂,v₁,write,dst,zero])
  have e₅ := Eval.binary .add (m:=v₄) (last.down (j:=11) (by omega))
    a₄₆ a₂ size.data (by simp [Bin.apply,v₄,v₃,v₂,v₁,write,modulus,zero])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_,?_,?_,write_same ..,?_⟩
  · simp [v₄,v₃,v₂,v₁,write]
  · simp [v₄,v₃,v₂,write]
  · simp [v₄,v₃,write]
  · simp [v₄,write]
  · intro j a b c d e
    simp [v₄,v₃,v₂,v₁,write,a,b,c,d,e]

theorem finish_eval {f g : Fin Q → Int} (pos : 0 < Q) (radix : 0 < r) (cap : Q ≤ r^d)
    (zero : m 2 = 0) (one : m 3 = 1) (src : m 26 = s) (dst : m 27 = y)
    (count : m 48 = ↑((size r)^d : Nat)) (digits : m 29 = d) (modulus : m 46 = Q)
    (far : 64 ≤ s) (far' : 64 ≤ y) (sep : s+(size r)^d ≤ y ∨ y+Q ≤ s)
    (last : Addr H W (s+(size r)^d)) (last' : Addr H W (y+Q))
    (dim : size r ≤ 2^k) (fits : Q ≤ 2^k) (bits : 4*k*(d+1)+d+20 ≤ W)
    (width : exponent r d w + Cyclic.widthConstant r + d + 4 ≤ W)
    (hf : ∀ i, (f i).natAbs ≤ 2^w) (hg : ∀ i, (g i).natAbs ≤ 2^w)
    (source : ∀ z, m (s+(index z).val) = read (size r) d (transformed r d f g).1 z) :
    ∃ t, Eval H W (finish r) m t (finishCost r d Q) ∧
      (∀ i : Fin Q, t (y+i.val) = Cyclic.convolution f g i) ∧
      (∀ j, j < 10 ∨ 45 < j → j < y ∨ y+Q ≤ j → t j = m j) := by
  obtain ⟨u,setup,uc,ud,um,uy,uq,frame⟩ := setupFinish_eval zero dst count digits modulus
    far' (last.down (by omega)) last' (by omega)
  have init (j : Nat) (hj : j < 10 ∨ j = 26 ∨ j = 27 ∨ 45 < j) : u j = m j :=
    frame _ (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨v,fill,cleared,keep⟩ := clear_eval ((init 2 (by decide)).trans zero)
    ((init 3 (by decide)).trans one) uy uq far' last'
  have same (j : Nat) (hj : j < 10 ∨ j = 26 ∨ j = 27 ∨ 45 < j)
      (out : j < y ∨ y+Q ≤ j) : v j = m j :=
    (keep _ (by omega) (by omega) out).trans (init j hj)
  have vz := (same 2 (by decide) (by omega)).trans zero
  have vo := (same 3 (by decide) (by omega)).trans one
  have vs := (same 26 (by decide) (by omega)).trans src
  have vy := (same 27 (by decide) (by omega)).trans dst
  have vd := (keep 31 (by decide) (by decide) (by omega)).trans ud
  have vm := (keep 32 (by decide) (by decide) (by omega)).trans um
  have vc := (keep 28 (by decide) (by decide) (by omega)).trans uc
  have fresh (z : Word (size r) d) :
      v (s+(index z).val) = read (size r) d (transformed r d f g).1 z := by
    have lt := (index z).isLt
    exact (same _ (by omega) (by omega)).trans (source z)
  obtain ⟨a,scattered,partialSums,save⟩ := scatter_eval pos radix vz vo vs vy vc vd vm
    far far' sep last last' dim fits bits (by omega) hf hg fresh (fun i => cleared _ i.isLt)
  have kept (j : Nat) (hj : j < 10 ∨ j = 27 ∨ j = 31 ∨ j = 32) : a j = v j :=
    save _ (by unfold scatterKeep; omega) (by omega)
  obtain ⟨t,divided,answer,rest⟩ := divide_eval ((kept 2 (by decide)).trans vz)
    ((kept 3 (by decide)).trans vo) ((kept 27 (by decide)).trans vy)
    ((kept 31 (by decide)).trans vd) ((kept 32 (by decide)).trans vm)
    pos cap far' last' hf hg width partialSums
  rw [finishCost,show scatterCost r d + 4*d + 12*Q + 13 =
    5+(5*Q+1+(scatterCost r d+(4*d+7*Q+7))) by omega]
  refine ⟨_,setup.seq (fill.seq (scattered.seq divided)),answer,?_⟩
  intro j hj out
  rw [rest j (by omega) out,save j (by unfold scatterKeep; omega) out,same j (by omega) out]

end MSSC.RAM.Flow.FoldK
