import MSSC.FlowStep

/-! Append one weight when the position is free. The two slice
counts, remaining length and source cursor advance on both paths. -/
namespace MSSC.RAM.Flow.ShapeK

variable {H W w a b x y r : Nat} {f c d : Bool} {m : Mem}

private def appendWeight : Cmd :=
  .branch 14 2 (.seq (.op (.store 17 11)) (.op (.add 17 17 3))) .skip

private theorem appendWeight_eval (z : m 2 = 0) (one : m 3 = 1) (weight : m 11 = w)
    (free : m 14 = if f then 1 else 0) (dst : m 17 = b)
    (lo : 80 ≤ b) (last : Addr H W (b+1)) (fit : Data W (w : Int)) :
    ∃ t, Eval H W appendWeight m t (1+3*f.toNat) ∧ t 17 = ↑(b+f.toNat : Nat) ∧
      (f = true → t b = w) ∧ (∀ j, j ≠ 17 → (f = true → j ≠ b) → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 17) : Addr H W j := last.down (by omega)
  have test := reg 14 (by decide)
  cases f with
  | false =>
    exact ⟨m,.elseNonpos test (by simp [free]) (.skip _),dst,
      fun h => by contradiction,fun _ _ _ => rfl⟩
  | true =>
    have ptr := reg 17 (by decide)
    let s := write m b w
    have store := Eval.store ptr (reg 11 (by decide)) (last.down (by omega)) fit dst weight
    have inc := Eval.binary .add (m:=s) ptr ptr (reg 3 (by decide)) last.data
      (by simp [s,write,Bin.apply,show 17 ≠ b by omega,show 3 ≠ b by omega,dst,one])
    have ret : write s 17 (b+1 : Nat) 2 ≤ 0 := by
      simp [s,write,show 2 ≠ b by omega,z]
    refine ⟨_,.thenPos test (by simp [free]) (store.seq inc) (reg 2 (by decide)) ret,
      write_same ..,fun _ => ?_,?_⟩
    · simp [s,write,show b ≠ 17 by omega]
    · intro j hj away
      simp [s,write,hj,away rfl]

def push : Cmd :=
  .seq appendWeight
  (.seq (.op (.add 18 18 15))
  (.seq (.op (.add 19 19 16))
  (.seq (.op (.sub 20 20 3)) (.op (.add 21 21 3)))))

theorem push_exact (z : m 2 = 0) (one : m 3 = 1) (weight : m 11 = w)
    (free : m 14 = if f then 1 else 0) (first : m 15 = if c then 1 else 0)
    (second : m 16 = if d then 1 else 0) (dst : m 17 = b) (cx : m 18 = x)
    (cy : m 19 = y) (rem : m 20 = ↑(r+1 : Nat)) (src : m 21 = a)
    (lo : 80 ≤ b) (last : Addr H W (b+1)) (fit : Data W (w : Int))
    (next : Addr H W (a+1)) (dx : Addr H W (x+1)) (dy : Addr H W (y+1)) (dr : Addr H W r) :
    ∃ t, Eval H W push m t (5+3*f.toNat) ∧ t 17 = ↑(b+f.toNat : Nat) ∧
      t 18 = ↑(x+c.toNat : Nat) ∧ t 19 = ↑(y+d.toNat : Nat) ∧ t 20 = r ∧
      t 21 = ↑(a+1 : Nat) ∧ (f = true → t b = w) ∧
      (∀ j, (j < 17 ∨ 21 < j) → (f = true → j ≠ b) → t j = m j) := by
  obtain ⟨s,ev,ptr,out,save⟩ := appendWeight_eval z one weight free dst lo last fit
  have reg (j : Nat) (hj : j ≤ 21) : Addr H W j := last.down (by omega)
  have same (j : Nat) (hj : j ≤ 21) (ne : j ≠ 17) : s j = m j :=
    save j ne (fun _ => by omega)
  have r₃ := reg 3 (by decide)
  have r₁₈ := reg 18 (by decide)
  have r₁₉ := reg 19 (by decide)
  have r₂₀ := reg 20 (by decide)
  have r₂₁ := reg 21 (by decide)
  have hx : Addr H W (x+c.toNat) := dx.down (by cases c <;> simp)
  have hy : Addr H W (y+d.toNat) := dy.down (by cases d <;> simp)
  let u := write s 18 (x+c.toNat : Nat)
  let v := write u 19 (y+d.toNat : Nat)
  let t := write v 20 r
  have e₁ := Eval.binary .add (m:=s) r₁₈ r₁₈ (reg 15 (by decide)) hx.data (by
    rw [Bin.apply,same 18 (by decide) (by decide),same 15 (by decide) (by decide),cx,first]
    cases c <;> simp)
  have e₂ := Eval.binary .add (m:=u) r₁₉ r₁₉ (reg 16 (by decide)) hy.data (by
    cases d <;> simp [u,write,Bin.apply,same 19 (by decide) (by decide),
      same 16 (by decide) (by decide),cy,second])
  have e₃ := Eval.binary .sub (m:=v) r₂₀ r₂₀ r₃ dr.data (by
    simp [v,u,write,Bin.apply,same 20 (by decide) (by decide),
      same 3 (by decide) (by decide),rem,one])
  have e₄ := Eval.binary .add (m:=t) r₂₁ r₂₁ r₃ next.data (by
    simp [t,v,u,write,Bin.apply,same 21 (by decide) (by decide),
      same 3 (by decide) (by decide),src,one])
  rw [show 5+3*f.toNat = 1+3*f.toNat+(1+(1+(1+1))) by omega]
  refine ⟨_,ev.seq (e₁.seq (e₂.seq (e₃.seq e₄))),?_,?_,?_,?_,write_same ..,?_,?_⟩
  · simp [t,v,u,write,ptr]
  · simp [t,v,u,write]
  · simp [t,v,write]
  · simp [t,write]
  · intro h
    simp [t,v,u,write,show b ≠ 18 by omega,show b ≠ 19 by omega,show b ≠ 20 by omega,
      show b ≠ 21 by omega,out h]
  · intro j hj away
    simp [t,v,u,write,show j ≠ 18 by omega,show j ≠ 19 by omega,show j ≠ 20 by omega,
      show j ≠ 21 by omega,save j (by omega) away]

theorem push_eval (z : m 2 = 0) (one : m 3 = 1) (weight : m 11 = w)
    (free : m 14 = if f then 1 else 0) (first : m 15 = if c then 1 else 0)
    (second : m 16 = if d then 1 else 0) (dst : m 17 = b) (cx : m 18 = x)
    (cy : m 19 = y) (rem : m 20 = ↑(r+1 : Nat)) (src : m 21 = a)
    (lo : 80 ≤ b) (last : Addr H W (b+1)) (fit : Data W (w : Int))
    (next : Addr H W (a+1)) (dx : Addr H W (x+1)) (dy : Addr H W (y+1)) (dr : Addr H W r) :
    ∃ t l, l ≤ 12 ∧ Eval H W push m t l ∧ t 17 = ↑(b+f.toNat : Nat) ∧
      t 18 = ↑(x+c.toNat : Nat) ∧ t 19 = ↑(y+d.toNat : Nat) ∧ t 20 = r ∧
      t 21 = ↑(a+1 : Nat) ∧ (f = true → t b = w) ∧
      (∀ j, (j < 17 ∨ 21 < j) → (f = true → j ≠ b) → t j = m j) := by
  obtain ⟨t,h⟩ := push_exact z one weight free first second dst cx cy rem src lo last fit next dx dy dr
  exact ⟨t,5+3*f.toNat,by cases f <;> decide,h⟩

end MSSC.RAM.Flow.ShapeK
