import MSSC.FlowStep

/-! Copy a range into a disjoint higher range. The source remains
intact, and the only temporary registers are 4 through 7. -/
namespace MSSC.RAM.Flow.Copy

def body : Cmd :=
  .seq (.op (.load 7 5))
  (.seq (.op (.store 6 7))
  (.seq (.op (.add 5 5 3))
  (.seq (.op (.add 6 6 3))
        (.op (.sub 4 4 3)))))

def code : Cmd := .loop 4 2 body

theorem emission : code.emit 0 =
    [.jumpLE 4 7,.load 7 5,.store 6 7,.add 5 5 3,.add 6 6 3,.sub 4 4 3,.jumpLE 2 0] := rfl

variable {H W src dst L : Nat} {m : Mem}

private theorem copy_one (z : m 2 = 0) (o : m 3 = 1) (num : m 4 = ↑(L+1 : Nat))
    (fromAddr : m 5 = src) (toAddr : m 6 = dst)
    (far : 64 ≤ src) (sep : src+(L+1) ≤ dst) (last : Addr H W (dst+(L+1)))
    (data : Data W (m src)) :
    ∃ u, Eval H W body m u 5 ∧ u 2 = 0 ∧ u 3 = 1 ∧ u 4 = L ∧
      u 5 = ↑(src+1 : Nat) ∧ u 6 = ↑(dst+1 : Nat) ∧ u dst = m src ∧
      ∀ j, (j < 2 ∨ 8 ≤ j) → j ≠ dst → u j = m j := by
  have a₃ : Addr H W 3 := last.down (by omega)
  have a₄ : Addr H W 4 := last.down (by omega)
  have a₅ : Addr H W 5 := last.down (by omega)
  have a₆ : Addr H W 6 := last.down (by omega)
  have a₇ : Addr H W 7 := last.down (by omega)
  have s : Addr H W src := last.down (by omega)
  have d : Addr H W dst := last.down (by omega)
  have s' : Addr H W (src+1) := last.down (by omega)
  have d' : Addr H W (dst+1) := last.down (by omega)
  have count : Addr H W L := last.down (by omega)
  have e₁ := Eval.load a₇ a₅ s data fromAddr rfl
  let m₁ := write m 7 (m src)
  have e₂ := Eval.store (m:=m₁) a₆ a₇ d data (by simp [m₁,write,toAddr]) (by simp [m₁])
  let m₂ := write m₁ dst (m src)
  have e₃ := Eval.binary .add (m:=m₂) a₅ a₅ a₃ s'.data (by
    simp [m₂,m₁,write,Bin.apply,show 5 ≠ dst by omega,show 3 ≠ dst by omega,fromAddr,o])
  let m₃ := write m₂ 5 (↑(src+1 : Nat))
  have e₄ := Eval.binary .add (m:=m₃) a₆ a₆ a₃ d'.data (by
    simp [m₃,m₂,m₁,write,Bin.apply,show 6 ≠ dst by omega,show 3 ≠ dst by omega,toAddr,o])
  let m₄ := write m₃ 6 (↑(dst+1 : Nat))
  have e₅ := Eval.binary .sub (m:=m₄) a₄ a₄ a₃ count.data (by
    simp [m₄,m₃,m₂,m₁,write,Bin.apply,show 4 ≠ dst by omega,show 3 ≠ dst by omega,num,o])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),?_,?_,?_,?_,?_,?_,?_⟩
  · simp [m₄,m₃,m₂,m₁,write,show 2 ≠ dst by omega,z]
  · simp [m₄,m₃,m₂,m₁,write,show 3 ≠ dst by omega,o]
  · rfl
  · simp [m₄,m₃,write]
  · simp [m₄,write]
  · simp [m₄,m₃,m₂,write,show dst ≠ 4 by omega,show dst ≠ 5 by omega,show dst ≠ 6 by omega]
  · intro j hj ne
    simp [m₄,m₃,m₂,m₁,write,ne,show j ≠ 4 by omega,show j ≠ 5 by omega,
      show j ≠ 6 by omega,show j ≠ 7 by omega]

theorem copy_eval (z : m 2 = 0) (o : m 3 = 1) (num : m 4 = L)
    (fromAddr : m 5 = src) (toAddr : m 6 = dst)
    (far : 64 ≤ src) (sep : src+L ≤ dst) (last : Addr H W (dst+L))
    (data : ∀ i : Nat, i < L → Data W (m (src+i))) :
    ∃ t, Eval H W code m t (7*L+1) ∧
      (∀ i : Nat, i < L → t (dst+i) = m (src+i)) ∧
      (∀ j, (j < 2 ∨ 8 ≤ j) → (j < dst ∨ dst+L ≤ j) → t j = m j) := by
  induction L generalizing src dst m with
  | zero =>
    refine ⟨m,.done (last.down (by omega)) (by simp [num]),?_,fun _ _ _ => rfl⟩
    intro i hi
    omega
  | succ L ih =>
    obtain ⟨u,step,uz,uo,un,us,ud,first,same⟩ :=
      copy_one z o num fromAddr toAddr far sep last (data 0 (by omega))
    have fresh (i : Nat) (hi : i < L) : u (src+1+i) = m (src+(i+1)) := by
      rw [same _ (by omega) (by omega),show src+1+i = src+(i+1) by omega]
    have remain (i : Nat) (hi : i < L) : Data W (u (src+1+i)) := by
      rw [fresh i hi]
      exact data _ (by omega)
    obtain ⟨t,rest,copied,kept⟩ := ih uz uo un us ud (by omega) (by omega)
      (last.down (by omega)) remain
    refine ⟨t,?_,?_,?_⟩
    · rw [show 7*(L+1)+1 = 1+5+1+(7*L+1) by omega]
      exact .again (last.down (by omega)) (by rw [num]; omega) step
        (last.down (by omega)) (by simp [uz]) rest
    · intro i hi
      cases i with
      | zero => exact (kept dst (by omega) (by omega)).trans first
      | succ i =>
        rw [show dst+(i+1) = dst+1+i by omega,copied _ (by omega),fresh _ (by omega)]
    · intro j hj out
      exact (kept j hj (by omega)).trans (same j hj (by omega))

end MSSC.RAM.Flow.Copy
