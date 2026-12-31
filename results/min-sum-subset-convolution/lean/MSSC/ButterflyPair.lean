import MSSC.ButterflyZip
import MSSC.FlowIterations

/-! One iteration of a butterfly layer over two adjacent ranges of
length L. The destination cursor becomes the start of the next pair. -/
namespace MSSC.RAM.Flow.Butterfly

def pair (b : Bin) : Cmd :=
  .seq (.op (.add 19 18 2))
  (.seq (.op (.add 18 18 12))
  (.seq (.op (.add 20 12 2))
  (.seq (zip b) (.op (.sub 16 16 3)))))

theorem pair_eval {H W p L r : Nat} {m : Mem} (b : Bin) (z : m 2 = 0) (o : m 3 = 1)
    (size : m 12 = L) (cnt : m 16 = ↑(r+1 : Nat)) (ptr : m 18 = p)
    (far : 64 ≤ p) (last : Addr H W (p+L+L)) (rem : Addr H W r)
    (data : ∀ i, i < L → Data W (m (p+L+i)) ∧ Data W (m (p+i)) ∧
      Data W (b.apply (m (p+L+i)) (m (p+i)))) :
    ∃ t, Iter H W 16 2 (pair b) m t (9*L+7) ∧ t 16 = r ∧ t 18 = ↑(p+L+L : Nat) ∧
      (∀ i, i < L → t (p+L+i) = b.apply (m (p+L+i)) (m (p+i))) ∧
      (∀ j, (j < 16 ∨ 22 < j) → (j < p+L ∨ p+L+L ≤ j) → t j = m j) := by
  have a₂ : Addr H W 2 := last.down (by omega)
  have a₃ : Addr H W 3 := last.down (by omega)
  have a₁₂ : Addr H W 12 := last.down (by omega)
  have a₁₆ : Addr H W 16 := last.down (by omega)
  have a₁₈ : Addr H W 18 := last.down (by omega)
  have a₁₉ : Addr H W 19 := last.down (by omega)
  have a₂₀ : Addr H W 20 := last.down (by omega)
  have low : Addr H W p := last.down (by omega)
  have high : Addr H W (p+L) := last.down (by omega)
  have len : Addr H W L := last.down (by omega)
  let s₁ := write m 19 p
  let s₂ := write s₁ 18 ((p+L : Nat) : Int)
  let s := write s₂ 20 L
  have first := Eval.binary .add (m:=m) a₁₉ a₁₈ a₂ low.data (by simp [Bin.apply,ptr,z])
  have second := Eval.binary .add (m:=s₁) a₁₈ a₁₈ a₁₂ high.data
    (by simp [Bin.apply,s₁,write,ptr,size])
  have third := Eval.binary .add (m:=s₂) a₂₀ a₁₂ a₂ len.data
    (by simp [Bin.apply,s₂,s₁,write,size,z])
  have save (j : Nat) (hj : j < 18 ∨ 22 < j) : s j = m j := by
    simp [s,s₂,s₁,write,show j ≠ 18 by omega,show j ≠ 19 by omega,show j ≠ 20 by omega]
  have input (i : Nat) (h : i < L) : Data W (s (p+L+i)) ∧ Data W (s (p+i)) ∧
      Data W (b.apply (s (p+L+i)) (s (p+i))) := by
    rw [save _ (by omega),save (p+i) (by omega)]
    exact data i h
  obtain ⟨u,update,next,values,kept⟩ := zip_eval b
    ((save 2 (by omega)).trans z) ((save 3 (by omega)).trans o)
    (hi:=p+L) (by simp [s,s₂,write]) (by simp [s,s₂,s₁,write])
    (write_same ..) far (Nat.le_refl _) last input
  have frame (j : Nat) (hj : j < 18 ∨ 22 < j) (out : j < p+L ∨ p+L+L ≤ j) :
      u j = m j := (kept j hj out).trans (save j hj)
  have dec := Eval.binary .sub (m:=u) a₁₆ a₁₆ a₃ rem.data (by
    simp [Bin.apply,frame 16 (by omega) (by omega),frame 3 (by omega) (by omega),cnt,o])
  have back : write u 16 r 2 ≤ 0 := by simp [write,frame 2 (by omega) (by omega),z]
  refine ⟨write u 16 r,?_,write_same ..,by simp [write,next],?_,?_⟩
  · rw [show 9*L+7 = 1+(1+(1+(1+(9*L+1+1))))+1 by omega]
    exact Iter.single a₁₆ (by rw [cnt]; omega)
      (first.seq (second.seq (third.seq (update.seq dec)))) a₂ back
  · intro i h
    rw [write_other (by omega),values i h,save _ (by omega),save (p+i) (by omega)]
  · intro j hj out
    rw [write_other (by omega),frame j (by omega) out]

end MSSC.RAM.Flow.Butterfly
