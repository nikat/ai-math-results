import MSSC.FlowStep

/-! Binary operations on disjoint ranges of equal length. The upper
range receives the result. For subtraction, the upper entry is the
minuend and the lower entry is the subtrahend. -/
namespace MSSC.RAM.Flow.Butterfly

private def pairOp (b : Bin) : Cmd :=
  .seq (.op (.load 21 18))
  (.seq (.op (.load 22 19))
  (.seq (.op (b.op 21 21 22))
  (.seq (.op (.store 18 21))
  (.seq (.op (.add 18 18 3))
  (.seq (.op (.add 19 19 3))
        (.op (.sub 20 20 3)))))))

def zip (b : Bin) : Cmd := .loop 20 2 (pairOp b)

variable {H W lo hi L : Nat} {m : Mem}

private theorem pairOp_eval (b : Bin) (o : m 3 = 1)
    (dst : m 18 = hi) (src : m 19 = lo) (cnt : m 20 = ↑(L+1 : Nat))
    (far : 64 ≤ lo) (sep : lo+(L+1) ≤ hi) (last : Addr H W (hi+(L+1)))
    (data : Data W (m hi) ∧ Data W (m lo) ∧ Data W (b.apply (m hi) (m lo))) :
    ∃ u, Eval H W (pairOp b) m u 7 ∧ u 18 = ↑(hi+1 : Nat) ∧
      u 19 = ↑(lo+1 : Nat) ∧ u 20 = L ∧ u hi = b.apply (m hi) (m lo) ∧
      ∀ j, (j < 18 ∨ 22 < j) → j ≠ hi → u j = m j := by
  have a₃ : Addr H W 3 := last.down (by omega)
  have a₁₈ : Addr H W 18 := last.down (by omega)
  have a₁₉ : Addr H W 19 := last.down (by omega)
  have a₂₀ : Addr H W 20 := last.down (by omega)
  have a₂₁ : Addr H W 21 := last.down (by omega)
  have a₂₂ : Addr H W 22 := last.down (by omega)
  have s : Addr H W lo := last.down (by omega)
  have d : Addr H W hi := last.down (by omega)
  have s' : Addr H W (lo+1) := last.down (by omega)
  have d' : Addr H W (hi+1) := last.down (by omega)
  have count : Addr H W L := last.down (by omega)
  let v₁ := write m 21 (m hi)
  let v₂ := write v₁ 22 (m lo)
  let v₃ := write v₂ 21 (b.apply (m hi) (m lo))
  let v₄ := write v₃ hi (b.apply (m hi) (m lo))
  let v₅ := write v₄ 18 ((hi+1 : Nat) : Int)
  let v₆ := write v₅ 19 ((lo+1 : Nat) : Int)
  have e₁ := Eval.load a₂₁ a₁₈ d data.1 dst rfl
  have e₂ := Eval.load (m:=v₁) a₂₂ a₁₉ s data.2.1
    (by simp [v₁,write,src]) (by simp [v₁,write,show lo ≠ 21 by omega])
  have e₃ := Eval.binary b (m:=v₂) a₂₁ a₂₁ a₂₂ data.2.2
    (by simp [v₂,v₁,write])
  have e₄ := Eval.store (m:=v₃) a₁₈ a₂₁ d data.2.2
    (by simp [v₃,v₂,v₁,write,dst]) (write_same ..)
  have low (j : Nat) (hj : j ≤ 20) : v₄ j = m j := by
    simp [v₄,v₃,v₂,v₁,write,show j ≠ hi by omega,show j ≠ 21 by omega,show j ≠ 22 by omega]
  have e₅ := Eval.binary .add (m:=v₄) a₁₈ a₁₈ a₃ d'.data (by
    simp [Bin.apply,low 18 (by decide),low 3 (by decide),dst,o])
  have e₆ := Eval.binary .add (m:=v₅) a₁₉ a₁₉ a₃ s'.data (by
    simp [v₅,write,Bin.apply,low 19 (by decide),low 3 (by decide),src,o])
  have e₇ := Eval.binary .sub (m:=v₆) a₂₀ a₂₀ a₃ count.data (by
    simp [v₆,v₅,write,Bin.apply,low 20 (by decide),low 3 (by decide),cnt,o])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq e₇))))),?_,?_,write_same ..,?_,?_⟩
  · simp [v₆,v₅,write]
  · simp [v₆,write]
  · simp [v₆,v₅,v₄,write,show hi ≠ 18 by omega,show hi ≠ 19 by omega,show hi ≠ 20 by omega]
  · intro j hj ne
    simp [v₆,v₅,v₄,v₃,v₂,v₁,write,ne,show j ≠ 18 by omega,show j ≠ 19 by omega,
      show j ≠ 20 by omega,show j ≠ 21 by omega,show j ≠ 22 by omega]

theorem zip_eval (b : Bin) (z : m 2 = 0) (o : m 3 = 1)
    (dst : m 18 = hi) (src : m 19 = lo) (cnt : m 20 = L)
    (far : 64 ≤ lo) (sep : lo+L ≤ hi) (last : Addr H W (hi+L))
    (data : ∀ i : Nat, i < L → Data W (m (hi+i)) ∧ Data W (m (lo+i)) ∧
      Data W (b.apply (m (hi+i)) (m (lo+i)))) :
    ∃ t, Eval H W (zip b) m t (9*L+1) ∧ t 18 = ↑(hi+L : Nat) ∧
      (∀ i : Nat, i < L → t (hi+i) = b.apply (m (hi+i)) (m (lo+i))) ∧
      (∀ j, (j < 18 ∨ 22 < j) → (j < hi ∨ hi+L ≤ j) → t j = m j) := by
  induction L generalizing lo hi m with
  | zero =>
    refine ⟨m,.done (last.down (by omega)) (by simp [cnt]),dst,?_,fun _ _ _ => rfl⟩
    intro i h
    omega
  | succ L ih =>
    obtain ⟨u,step,ud,us,un,first,same⟩ := pairOp_eval b o dst src cnt far sep last
      (data 0 (by omega))
    have uz := (same 2 (by omega) (by omega)).trans z
    have uo := (same 3 (by omega) (by omega)).trans o
    have upper (i : Nat) : u (hi+1+i) = m (hi+(i+1)) := by
      rw [same _ (by omega) (by omega),show hi+1+i = hi+(i+1) by omega]
    have lower (i : Nat) (h : i < L) : u (lo+1+i) = m (lo+(i+1)) := by
      rw [same _ (by omega) (by omega),show lo+1+i = lo+(i+1) by omega]
    have remain (i : Nat) (h : i < L) : Data W (u (hi+1+i)) ∧ Data W (u (lo+1+i)) ∧
        Data W (b.apply (u (hi+1+i)) (u (lo+1+i))) := by
      rw [upper i,lower i h]
      exact data _ (by omega)
    obtain ⟨t,rest,endptr,vals,kept⟩ := ih uz uo ud us un (by omega) (by omega)
      (last.down (by omega)) remain
    refine ⟨t,?_,?_,?_,?_⟩
    · rw [show 9*(L+1)+1 = 1+7+1+(9*L+1) by omega]
      exact .again (last.down (by omega)) (by rw [cnt]; omega) step
        (last.down (by omega)) (by simp [uz]) rest
    · rw [endptr,show hi+1+L = hi+(L+1) by omega]
    · intro i h
      cases i with
      | zero => exact (kept hi (by omega) (by omega)).trans first
      | succ i =>
        rw [show hi+(i+1) = hi+1+i by omega,vals _ (by omega),upper,lower _ (by omega),
          show hi+1+i = hi+(i+1) by omega]
    · intro j hj out
      exact (kept j hj (by omega)).trans (same j hj (by omega))

end MSSC.RAM.Flow.Butterfly
