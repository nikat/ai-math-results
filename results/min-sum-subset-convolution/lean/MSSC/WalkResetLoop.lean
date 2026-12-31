import MSSC.FlowStep

/-! A stride-three pass over the output records. The cursor skips
the minimum and overwrites only the two tag counts. -/
namespace MSSC.RAM.Flow.Walk

private def erasePair : Cmd :=
  .seq (.op (.add 5 5 3))
  (.seq (.op (.store 5 2))
  (.seq (.op (.add 5 5 3))
  (.seq (.op (.store 5 2))
  (.seq (.op (.add 5 5 3))
        (.op (.sub 4 4 3))))))

def resetLoop : Cmd := .loop 4 2 erasePair

variable {H W ptr L : Nat} {m : Mem}

private theorem erasePair_eval (h : Scatter.Header m (L+1) ptr)
    (far : 64 ≤ ptr) (last : Addr H W (ptr+3*(L+1))) :
    ∃ t, Eval H W erasePair m t 6 ∧ Scatter.Header t L (ptr+3) ∧
      t (ptr+1) = 0 ∧ t (ptr+2) = 0 ∧
      ∀ j, j ≠ 4 → j ≠ 5 → j ≠ ptr+1 → j ≠ ptr+2 → t j = m j := by
  have a₂ : Addr H W 2 := last.down (by omega)
  have a₃ : Addr H W 3 := last.down (by omega)
  have a₄ : Addr H W 4 := last.down (by omega)
  have a₅ : Addr H W 5 := last.down (by omega)
  have p₁ : Addr H W (ptr+1) := last.down (by omega)
  have p₂ : Addr H W (ptr+2) := last.down (by omega)
  have p₃ : Addr H W (ptr+3) := last.down (by omega)
  have count : Addr H W L := last.down (by omega)
  have zero : Data W 0 := (last.down (j:=0) (by omega)).data
  let s₁ := write m 5 ((ptr+1 : Nat) : Int)
  let s₂ := write s₁ (ptr+1) 0
  let s₃ := write s₂ 5 ((ptr+2 : Nat) : Int)
  let s₄ := write s₃ (ptr+2) 0
  let s₅ := write s₄ 5 ((ptr+3 : Nat) : Int)
  have e₁ := Eval.binary .add (m:=m) a₅ a₅ a₃ p₁.data
    (by simp [Bin.apply,h.cursor,h.one])
  have e₂ := Eval.store (m:=s₁) a₅ a₂ p₁ zero (write_same ..) (by simp [s₁,write,h.zero])
  have low₂ (j : Nat) (hj : j < 5) : s₂ j = m j := by
    simp [s₂,s₁,write,show j ≠ ptr+1 by omega,show j ≠ 5 by omega]
  have e₃ := Eval.binary .add (m:=s₂) a₅ a₅ a₃ p₂.data (by
    rw [Bin.apply,low₂ 3 (by decide),h.one]
    simp [s₂,s₁,write,show 5 ≠ ptr+1 by omega]
    omega)
  have e₄ := Eval.store (m:=s₃) a₅ a₂ p₂ zero (write_same ..)
    (by simp [s₃,write,low₂ 2 (by decide),h.zero])
  have low₄ (j : Nat) (hj : j < 5) : s₄ j = m j := by
    simp [s₄,s₃,write,show j ≠ ptr+2 by omega,show j ≠ 5 by omega,low₂ j hj]
  have e₅ := Eval.binary .add (m:=s₄) a₅ a₅ a₃ p₃.data (by
    rw [Bin.apply,low₄ 3 (by decide),h.one]
    simp [s₄,s₃,write,show 5 ≠ ptr+2 by omega]
    omega)
  have e₆ := Eval.binary .sub (m:=s₅) a₄ a₄ a₃ count.data (by
    simp [Bin.apply,s₅,write,low₄ 3 (by decide),low₄ 4 (by decide),h.one,h.count])
  have keep (j : Nat) (a : j ≠ 4) (b : j ≠ 5) (c : j ≠ ptr+1) (d : j ≠ ptr+2) :
      write s₅ 4 L j = m j := by
    simp [s₅,s₄,s₃,s₂,s₁,write,a,b,c,d]
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),?_,?_,?_,keep⟩
  · exact ⟨(keep 2 (by omega) (by omega) (by omega) (by omega)).trans h.zero,
      (keep 3 (by omega) (by omega) (by omega) (by omega)).trans h.one,
      write_same ..,by simp [s₅,write]⟩
  · simp [s₅,s₄,s₃,s₂,write,show ptr+1 ≠ 4 by omega,show ptr+1 ≠ 5 by omega]
  · simp [s₅,s₄,write,show ptr+2 ≠ 4 by omega,show ptr+2 ≠ 5 by omega]

theorem resetLoop_eval (h : Scatter.Header m L ptr)
    (far : 64 ≤ ptr) (last : Addr H W (ptr+3*L)) :
    ∃ t, Eval H W resetLoop m t (8*L+1) ∧
      (∀ i, i < L → t (ptr+3*i) = m (ptr+3*i) ∧
        t (ptr+3*i+1) = 0 ∧ t (ptr+3*i+2) = 0) ∧
      ∀ j, j ≠ 4 → j ≠ 5 → (j < ptr ∨ ptr+3*L ≤ j) → t j = m j := by
  induction L generalizing m ptr with
  | zero =>
    refine ⟨m,.done (last.down (by omega)) (by simp [h.count]),?_,fun _ _ _ _ => rfl⟩
    intro i hi
    omega
  | succ L ih =>
    obtain ⟨s,step,hs,x,y,same⟩ := erasePair_eval h far last
    obtain ⟨t,rest,cells,keep⟩ := ih hs (by omega) (last.down (by omega))
    refine ⟨t,?_,?_,?_⟩
    · rw [show 8*(L+1)+1 = 1+6+1+(8*L+1) by omega]
      exact .again (last.down (by omega)) (by rw [h.count]; omega) step
        (last.down (by omega)) (by simp [hs.zero]) rest
    · intro i hi
      cases i with
      | zero =>
        exact ⟨(keep ptr (by omega) (by omega) (by omega)).trans
          (same ptr (by omega) (by omega) (by omega) (by omega)),
          (keep (ptr+1) (by omega) (by omega) (by omega)).trans x,
          (keep (ptr+2) (by omega) (by omega) (by omega)).trans y⟩
      | succ i =>
        rw [show ptr+3*(i+1) = ptr+3+3*i by omega]
        obtain ⟨val,counts⟩ := cells i (by omega)
        exact ⟨val.trans (same _ (by omega) (by omega) (by omega) (by omega)),counts⟩
    · intro j a b out
      exact (keep j a b (by omega)).trans (same j a b (by omega) (by omega))

end MSSC.RAM.Flow.Walk
