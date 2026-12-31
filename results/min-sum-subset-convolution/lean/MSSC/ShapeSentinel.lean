import MSSC.FlowStep

/-! A rejected descriptor receives a final empty slice of quota one.
The zero radix of that slice prevents any label from being emitted. -/
namespace MSSC.RAM.Flow.ShapeK

variable {H W b N : Nat} {m : Mem} {over bad : Bool}

def reject (side over bad : Bool) := over || (if side then bad else !bad)

private def sentinel : Cmd :=
  .seq (.op (.add 11 25 3))
  (.seq (.op (.store 25 2))
  (.seq (.op (.store 11 3)) (.op (.add 26 26 3))))

private theorem sentinel_eval (z : m 2 = 0) (one : m 3 = 1) (dst : m 25 = b)
    (num : m 26 = N) (lo : 80 ≤ b) (far : Addr H W (b+3)) (ctr : Addr H W (N+1)) :
    ∃ t, Eval H W sentinel m t 4 ∧ t 26 = ↑(N+1 : Nat) ∧ t b = 0 ∧ t (b+1) = 1 ∧
      (∀ j, (j < 11 ∨ 16 < j) → j ≠ 26 → j ≠ b → j ≠ b+1 → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 26) : Addr H W j := far.down (by omega)
  have r₃ := reg 3 (by decide)
  have r₁₁ := reg 11 (by decide)
  have r₂₅ := reg 25 (by decide)
  have r₂₆ := reg 26 (by decide)
  have next := far.down (j:=b+1) (by omega)
  have zero : Data W 0 := (reg 0 (by decide)).data
  have unit : Data W 1 := (reg 1 (by decide)).data
  let u := write m 11 (b+1 : Nat)
  let v := write u b 0
  let w := write v (b+1) 1
  have e₁ := Eval.binary .add (m:=m) r₁₁ r₂₅ r₃ next.data (by simp [Bin.apply,dst,one])
  have e₂ := Eval.store (m:=u) r₂₅ (reg 2 (by decide)) (far.down (j:=b) (by omega)) zero
    (by simp [u,write,dst]) (by simp [u,write,z])
  have e₃ := Eval.store (m:=v) r₁₁ r₃ next unit
    (by simp [v,u,write,show 11 ≠ b by omega]) (by simp [v,u,write,show 3 ≠ b by omega,one])
  have e₄ := Eval.binary .add (m:=w) r₂₆ r₂₆ r₃ ctr.data (by
    simp [Bin.apply,w,v,u,write,show 26 ≠ b by omega,show 26 ≠ b+1 by omega,
      show 3 ≠ b by omega,show 3 ≠ b+1 by omega,num,one])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq e₄)),write_same ..,?_,?_,?_⟩
  · simp [w,v,write,show b ≠ 26 by omega]
  · simp [w,write,show b+1 ≠ 26 by omega]
  · intro j hj a c d
    simp [w,v,u,write,show j ≠ 11 by omega,a,c,d]

def «seal» (side : Bool) : Cmd :=
  .branch 7 2 sentinel
    (.branch 22 2 (if side then sentinel else .skip) (if side then .skip else sentinel))

theorem seal_eval (side : Bool) (z : m 2 = 0) (one : m 3 = 1)
    (error : m 7 = if over then 1 else 0) (flag : m 22 = if bad then 1 else 0)
    (dst : m 25 = b) (num : m 26 = N)
    (lo : 80 ≤ b) (far : Addr H W (b+3)) (ctr : Addr H W (N+1)) :
    ∃ t l, l ≤ 16 ∧ Eval H W («seal» side) m t l ∧ t 26 = ↑(N+(reject side over bad).toNat : Nat) ∧
      (reject side over bad = true → t b = 0 ∧ t (b+1) = 1) ∧
      (∀ j, (j < 11 ∨ 16 < j) → j ≠ 26 → j ≠ b → j ≠ b+1 → t j = m j) := by
  obtain ⟨t,ev,inc,out,need,save⟩ := sentinel_eval z one dst num lo far ctr
  have r₂ := far.down (j:=2) (by omega)
  have r₇ := far.down (j:=7) (by omega)
  have r₂₂ := far.down (j:=22) (by omega)
  have ret : t 2 ≤ 0 :=
    Int.le_of_eq ((save _ (by decide) (by decide) (by omega) (by omega)).trans z)
  cases over with
  | true =>
    exact ⟨t,6,by decide,.thenPos r₇ (by simp [error]) ev r₂ ret,inc,
      fun _ => ⟨out,need⟩,save⟩
  | false =>
    have off : m 7 ≤ 0 := by simp [error]
    cases bad with
    | true =>
      have on : 0 < m 22 := by simp [flag]
      cases side with
      | true =>
        exact ⟨t,7,by decide,.elseNonpos r₇ off (.thenPos r₂₂ on ev r₂ ret),inc,
          fun _ => ⟨out,need⟩,save⟩
      | false =>
        exact ⟨m,3,by decide,
          .elseNonpos r₇ off (.thenPos r₂₂ on (.skip _) r₂ (Int.le_of_eq z)),num,
          fun h => by contradiction,fun _ _ _ _ _ => rfl⟩
    | false =>
      have no : m 22 ≤ 0 := by simp [flag]
      cases side with
      | true =>
        exact ⟨m,2,by decide,.elseNonpos r₇ off (.elseNonpos r₂₂ no (.skip _)),num,
          fun h => by contradiction,fun _ _ _ _ _ => rfl⟩
      | false =>
        exact ⟨t,6,by decide,.elseNonpos r₇ off (.elseNonpos r₂₂ no ev),inc,
          fun _ => ⟨out,need⟩,save⟩

end MSSC.RAM.Flow.ShapeK
