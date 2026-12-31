import MSSC.FoldIndex

/-! One RAM scatter step reads a transformed word, adds it to the
residue cell computed by the key program, and updates the two counters. -/
namespace MSSC.RAM.Flow.FoldK

/-- Registers 10 through 13 hold the countdown, value, address and sum.
Register 30 is the current index. The key program uses 33 through 45. -/
def scatterKeep (j : Nat) : Prop :=
  j < 10 ∨ (13 < j ∧ j < 30) ∨ j = 31 ∨ j = 32 ∨ 45 < j

def scatterWrite : Cmd :=
  .seq (.op (.add 11 26 30))
  (.seq (.op (.load 11 11))
  (.seq (.op (.add 12 27 33))
  (.seq (.op (.load 13 12))
  (.seq (.op (.add 13 13 11))
  (.seq (.op (.store 12 13))
  (.seq (.op (.add 30 30 3))
        (.op (.sub 10 10 3))))))))

def scatterStep (r : Nat) : Cmd := .seq (keyCmd r) scatterWrite

variable {r d k Q H W s y l : Nat} {m : Mem}

theorem scatterWrite_eval {i j : Nat}
    (one : m 3 = 1) (cnt : m 10 = ↑(l+1 : Nat))
    (src : m 26 = s) (dst : m 27 = y) (idx : m 30 = i) (key : m 33 = j)
    (far : 64 ≤ s) (far' : 64 ≤ y)
    (fromAddr : Addr H W (s+i)) (toAddr : Addr H W (y+j)) (rem : Addr H W l)
    (a : Data W (m (s+i))) (b : Data W (m (y+j)))
    (c : Data W (m (y+j) + m (s+i))) :
    ∃ t, Eval H W scatterWrite m t 8 ∧ t 10 = l ∧ t 30 = ↑(i+1 : Nat) ∧
      t (y+j) = m (y+j) + m (s+i) ∧
      (∀ p, scatterKeep p → p ≠ y+j → t p = m p) := by
  have a₃ : Addr H W 3 := fromAddr.down (by omega)
  have a₁₀ : Addr H W 10 := fromAddr.down (by omega)
  have a₁₁ : Addr H W 11 := fromAddr.down (by omega)
  have a₁₂ : Addr H W 12 := fromAddr.down (by omega)
  have a₁₃ : Addr H W 13 := fromAddr.down (by omega)
  have a₂₆ : Addr H W 26 := fromAddr.down (by omega)
  have a₂₇ : Addr H W 27 := fromAddr.down (by omega)
  have a₃₀ : Addr H W 30 := fromAddr.down (by omega)
  have a₃₃ : Addr H W 33 := fromAddr.down (by omega)
  have inc : Addr H W (i+1) := fromAddr.down (by omega)
  let v₁ := write m 11 (↑(s+i : Nat))
  let v₂ := write v₁ 11 (m (s+i))
  let v₃ := write v₂ 12 (↑(y+j : Nat))
  let v₄ := write v₃ 13 (m (y+j))
  let v₅ := write v₄ 13 (m (y+j) + m (s+i))
  let v₆ := write v₅ (y+j) (m (y+j) + m (s+i))
  let v₇ := write v₆ 30 (↑(i+1 : Nat))
  have e₁ := Eval.binary .add (m:=m) a₁₁ a₂₆ a₃₀ fromAddr.data
    (by simp [Bin.apply,src,idx])
  have e₂ := Eval.load (m:=v₁) a₁₁ a₁₁ fromAddr a (write_same ..)
    (by simp [v₁,write,show s+i ≠ 11 by omega])
  have e₃ := Eval.binary .add (m:=v₂) a₁₂ a₂₇ a₃₃ toAddr.data
    (by simp [v₂,v₁,write,Bin.apply,dst,key])
  have e₄ := Eval.load (m:=v₃) a₁₃ a₁₂ toAddr b (write_same ..)
    (by simp [v₃,v₂,v₁,write,show y+j ≠ 12 by omega,show y+j ≠ 11 by omega])
  have e₅ := Eval.binary .add (m:=v₄) a₁₃ a₁₃ a₁₁ c
    (by simp [v₄,v₃,v₂,write,Bin.apply])
  have e₆ := Eval.store (m:=v₅) a₁₂ a₁₃ toAddr c
    (by simp [v₅,v₄,v₃,write]) (write_same ..)
  have e₇ := Eval.binary .add (m:=v₆) a₃₀ a₃₀ a₃ inc.data
    (by simp [v₆,v₅,v₄,v₃,v₂,v₁,write,Bin.apply,idx,one,
      show 30 ≠ y+j by omega,show 3 ≠ y+j by omega])
  have e₈ := Eval.binary .sub (m:=v₇) a₁₀ a₁₀ a₃ rem.data
    (by simp [v₇,v₆,v₅,v₄,v₃,v₂,v₁,write,Bin.apply,cnt,one,
      show 10 ≠ y+j by omega,show 3 ≠ y+j by omega])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈)))))),
    write_same ..,?_,?_,?_⟩
  · simp [v₇,write]
  · simp [v₇,v₆,write,show y+j ≠ 30 by omega,show y+j ≠ 10 by omega]
  · intro p hp ne
    unfold scatterKeep at hp
    simp [v₇,v₆,v₅,v₄,v₃,v₂,v₁,write,ne,show p ≠ 10 by omega,show p ≠ 11 by omega,
      show p ≠ 12 by omega,show p ≠ 13 by omega,show p ≠ 30 by omega]

theorem scatterStep_eval (z : Kron.Word (Cyclic.size r) d)
    (pos : 0 < Q) (radix : 0 < r)
    (one : m 3 = 1) (cnt : m 10 = ↑(l+1 : Nat))
    (src : m 26 = s) (dst : m 27 = y) (idx : m 30 = ↑(Kron.index z).val)
    (digits : m 31 = d) (modulus : m 32 = Q)
    (far : 64 ≤ s) (far' : 64 ≤ y)
    (last : Addr H W (s+(Cyclic.size r)^d)) (last' : Addr H W (y+Q))
    (rem : l ≤ (Cyclic.size r)^d)
    (dim : Cyclic.size r ≤ 2^k) (fits : Q ≤ 2^k) (bits : 4*k*(d+1)+d+20 ≤ W)
    (a : Data W (m (s+(Kron.index z).val))) (b : Data W (m (y+Cyclic.value r z%Q)))
    (c : Data W (m (y+Cyclic.value r z%Q) + m (s+(Kron.index z).val))) :
    ∃ t, Eval H W (scatterStep r) m t (10*d+20) ∧ t 10 = l ∧
      t 30 = ↑((Kron.index z).val+1 : Nat) ∧
      t (y+Cyclic.value r z%Q) = m (y+Cyclic.value r z%Q) + m (s+(Kron.index z).val) ∧
      (∀ p, scatterKeep p → p ≠ y+Cyclic.value r z%Q → t p = m p) := by
  obtain ⟨u,key,ans,frame⟩ := key_exact z pos radix idx digits modulus
    (last.down (by omega)) dim fits bits
  have fromAddr : Addr H W (s+(Kron.index z).val) :=
    last.down (Nat.add_le_add_left (Nat.le_of_lt (Kron.index z).isLt) _)
  have toAddr : Addr H W (y+Cyclic.value r z%Q) :=
    last'.down (Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt _ pos)) _)
  have us := frame (s+(Kron.index z).val) (by omega)
  have uy := frame (y+Cyclic.value r z%Q) (by omega)
  obtain ⟨t,wr,tc,ti,cell,keep⟩ := scatterWrite_eval
    ((frame 3 (by omega)).trans one) ((frame 10 (by omega)).trans cnt)
    ((frame 26 (by omega)).trans src) ((frame 27 (by omega)).trans dst)
    ((frame 30 (by omega)).trans idx) ans far far' fromAddr toAddr
    (last.down (by omega)) (by rw [us]; exact a) (by rw [uy]; exact b)
    (by rw [uy,us]; exact c)
  rw [us,uy] at cell
  refine ⟨_,key.seq wr,tc,ti,cell,?_⟩
  intro p hp ne
  exact (keep p hp ne).trans (frame p (by unfold scatterKeep at hp; omega))

end MSSC.RAM.Flow.FoldK
