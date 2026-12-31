import MSSC.FlowStep

/-! The left side checks the encoded donor quota only when it is
nonzero. The right side checks the maximal mask against its quota.
Once a violation is recorded, subsequent checks keep it set. -/
namespace MSSC.RAM.Flow.ShapeK

variable {H W n x y q h i j : Nat} {m : Mem} {bad : Bool}

def violation (side : Bool) (x y q h : Nat) : Bool :=
  if side then decide (h ≠ 0 ∧ h+x ≠ 1+q+y) else decide (y ≠ q)

private def flag : Cmd :=
  .branch 11 2 (.op (.literal 22 1)) (.branch 12 2 (.op (.literal 22 1)) .skip)

private theorem flag_eval (z : m 2 = 0) (pos : m 11 = (x : Int)-y)
    (neg : m 12 = (y : Int)-x) (prev : m 22 = if bad then 1 else 0)
    (regs : Addr H W 79) :
    ∃ t l, l ≤ 4 ∧ Eval H W flag m t l ∧
      t 22 = (if bad || decide (x ≠ y) then 1 else 0) ∧ (∀ j, j ≠ 22 → t j = m j) := by
  have r₂ := regs.down (j:=2) (by decide)
  have r₁₁ := regs.down (j:=11) (by decide)
  have r₁₂ := regs.down (j:=12) (by decide)
  have mark : Eval H W (.op (.literal 22 1)) m (write m 22 1) 1 :=
    .op (.literal (regs.down (by decide)) (regs.down (j:=1) (by decide)).data)
  have ret : write m 22 1 2 ≤ 0 := by simp [write,z]
  by_cases gt : y < x
  · exact ⟨_,_,by decide,.thenPos r₁₁ (by omega) mark r₂ ret,
      by simp [show x ≠ y by omega],fun j hj => write_other hj ..⟩
  by_cases lt : x < y
  · exact ⟨_,_,by decide,.elseNonpos r₁₁ (by omega) (.thenPos r₁₂ (by omega) mark r₂ ret),
      by simp [show x ≠ y by omega],fun j hj => write_other hj ..⟩
  exact ⟨_,_,by decide,.elseNonpos r₁₁ (by omega) (.elseNonpos r₁₂ (by omega) (.skip m)),
    by simp [show x = y by omega,prev],fun _ _ => rfl⟩

private def compareRule (i j : Nat) : Cmd :=
  .seq (.op (.sub 11 i j)) (.seq (.op (.sub 12 2 11)) flag)

private theorem compareRule_eval (z : m 2 = 0) (a : m i = x) (b : m j = y)
    (prev : m 22 = if bad then 1 else 0) (ri : i ≤ 79) (rj : j ≤ 79)
    (hx : x ≤ 2*n+3) (hy : y ≤ 2*n+3) (bits : 2*n+7 ≤ W) (regs : Addr H W 79) :
    ∃ t l, l ≤ 6 ∧ Eval H W (compareRule i j) m t l ∧
      t 22 = (if bad || decide (x ≠ y) then 1 else 0) ∧
      (∀ j, (j < 11 ∨ 16 < j) → j ≠ 22 → t j = m j) := by
  have fit (v : Int) (hv : v.natAbs ≤ 2*n+3) : Data W v :=
    Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self v.natAbs) 2) (by omega)
  have r₁₁ := regs.down (j:=11) (by decide)
  let s := write m 11 ((x : Int)-y)
  let u := write s 12 ((y : Int)-x)
  have e₁ := Eval.binary .sub (m:=m) r₁₁ (regs.down ri) (regs.down rj)
    (fit ((x : Int)-y) (by omega)) (by rw [Bin.apply,a,b])
  have e₂ := Eval.binary .sub (m:=s) (regs.down (j:=12) (by decide))
    (regs.down (j:=2) (by decide)) r₁₁ (fit ((y : Int)-x) (by omega))
    (by simp [Bin.apply,s,write,z]; omega)
  obtain ⟨t,l,time,ev,out,keep⟩ := flag_eval (m:=u) (x:=x) (y:=y) (bad:=bad)
    (by simp [u,s,write,z]) (by simp [u,s,write]) (write_same ..) (by simp [u,s,write,prev]) regs
  refine ⟨_,_,?_,e₁.seq (e₂.seq ev),out,?_⟩
  · omega
  · intro j hj ne
    rw [keep j ne]
    simp [u,s,write,show j ≠ 11 by omega,show j ≠ 12 by omega]

private def testLeft : Cmd :=
  .seq (.op (.add 13 27 18))
  (.seq (.op (.add 14 3 23))
  (.seq (.op (.add 14 14 19)) (compareRule 13 14)))

def checkRule (side : Bool) : Cmd :=
  if side then .branch 27 2 testLeft .skip else compareRule 19 23

theorem checkRule_eval (side : Bool) (z : m 2 = 0) (one : m 3 = 1)
    (cx : m 18 = x) (cy : m 19 = y) (quota : m 23 = q) (check : m 27 = h)
    (prev : m 22 = if bad then 1 else 0)
    (hx : x ≤ n+1) (hy : y ≤ n+1) (hq : q ≤ n+1) (hh : h ≤ n+1)
    (bits : 2*n+7 ≤ W) (regs : Addr H W 79) :
    ∃ t l, l ≤ 20 ∧ Eval H W (checkRule side) m t l ∧
      t 22 = (if bad || violation side x y q h then 1 else 0) ∧
      (∀ j, (j < 11 ∨ 16 < j) → j ≠ 22 → t j = m j) := by
  cases side with
  | false =>
    obtain ⟨t,l,time,ev,out,keep⟩ := compareRule_eval z cy quota prev (by decide) (by decide)
      (by omega) (by omega) bits regs
    exact ⟨_,_,by omega,ev,out,keep⟩
  | true =>
    have r₂ := regs.down (j:=2) (by decide)
    have r₂₇ := regs.down (j:=27) (by decide)
    by_cases absent : h = 0
    · exact ⟨m,1,by decide,.elseNonpos r₂₇ (by omega) (.skip _),
        by simp [violation,absent,prev],fun _ _ _ => rfl⟩
    have fit (v : Nat) (hv : v ≤ 2*n+3) : Data W (v : Int) :=
      Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self v) 2) (by omega)
    have r₁₃ := regs.down (j:=13) (by decide)
    have r₁₄ := regs.down (j:=14) (by decide)
    let a := write m 13 (h+x : Nat)
    let b := write a 14 (1+q : Nat)
    let c := write b 14 (1+q+y : Nat)
    have add₁ := Eval.binary .add (m:=m) r₁₃ r₂₇ (regs.down (j:=18) (by decide))
      (fit (h+x) (by omega)) (by simp [Bin.apply,check,cx])
    have add₂ := Eval.binary .add (m:=a) r₁₄ (regs.down (j:=3) (by decide))
      (regs.down (j:=23) (by decide)) (fit (1+q) (by omega))
      (by simp [Bin.apply,a,write,one,quota])
    have add₃ := Eval.binary .add (m:=b) r₁₄ r₁₄ (regs.down (j:=19) (by decide))
      (fit (1+q+y) (by omega)) (by simp [Bin.apply,b,a,write,cy])
    have zero : c 2 = 0 := by simp [c,b,a,write,z]
    have keep (j : Nat) (hj : j < 11 ∨ 16 < j) : c j = m j := by
      simp [c,b,a,write,show j ≠ 13 by omega,show j ≠ 14 by omega]
    obtain ⟨t,l,time,ev,out,save⟩ := compareRule_eval (i:=13) (j:=14) (x:=h+x) (y:=1+q+y)
      zero (by simp [c,b,a,write]) (write_same ..) ((keep 22 (by decide)).trans prev)
      (by decide) (by decide) (by omega) (by omega) bits regs
    have run : Eval H W testLeft m t (1+(1+(1+l))) := add₁.seq (add₂.seq (add₃.seq ev))
    have ret : t 2 ≤ 0 := Int.le_of_eq ((save 2 (by decide) (by decide)).trans zero)
    refine ⟨_,_,?_,.thenPos r₂₇ (by omega) run r₂ ret,?_,
      fun j hj ne => (save j hj ne).trans (keep j hj)⟩
    · omega
    · simpa [violation,absent] using out

end MSSC.RAM.Flow.ShapeK
