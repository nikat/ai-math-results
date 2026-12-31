import MSSC.CyclicWidth
import MSSC.FlowStep

/-! Build the positive denominator in register 11. Each partial power
has an explicit width bound, including the initial empty product. -/
namespace MSSC.RAM.Flow.FoldK

private def raiseStep : Cmd := .seq (.op (.mul 11 11 10)) (.op (.sub 12 12 3))

def denominatorCmd (r : Nat) : Cmd :=
  .seq (.op (.literal 10 (Cyclic.scale (Cyclic.degree r))))
  (.seq (.op (.literal 11 1))
  (.seq (.op (.add 12 31 2))
        (.loop 12 2 raiseStep)))

private theorem nat_fit {N W : Nat} (bits : N+2 ≤ W) : Data W (N : Int) :=
  Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self N) 2) bits

private theorem raise_eval {d i j H W : Nat} {m : Mem} {c : Int}
    (zero : m 2 = 0) (one : m 3 = 1) (base : m 10 = c) (acc : m 11 = c^i)
    (cnt : m 12 = j) (tot : i+j = d) (reg : Addr H W 31)
    (safe : ∀ a, a ≤ d → Data W (c^a)) (bits : d+2 ≤ W) :
    ∃ t, Eval H W (.loop 12 2 raiseStep) m t (4*j+1) ∧ t 11 = c^d ∧
      (∀ a, a ≠ 11 → a ≠ 12 → t a = m a) := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₃ : Addr H W 3 := reg.down (by decide)
  have r₁₀ : Addr H W 10 := reg.down (by decide)
  have r₁₁ : Addr H W 11 := reg.down (by decide)
  have r₁₂ : Addr H W 12 := reg.down (by decide)
  induction j generalizing i m with
  | zero =>
    rw [Nat.add_zero] at tot
    subst i
    exact ⟨m,.done r₁₂ (by omega),acc,fun _ _ _ => rfl⟩
  | succ j ih =>
    let u := write m 11 (c^(i+1))
    let v := write u 12 j
    have mul := Eval.binary .mul (m:=m) r₁₁ r₁₁ r₁₀ (safe (i+1) (by omega))
      (by simp [Bin.apply,acc,base,Int.pow_succ])
    have dec := Eval.binary .sub (m:=u) r₁₂ r₁₂ r₃ (nat_fit (N:=j) (by omega))
      (by simp [Bin.apply,u,write,cnt,one])
    have vz : v 2 = 0 := by simp [v,u,write,zero]
    obtain ⟨t,loop,out,keep⟩ := ih (i:=i+1) vz (by simp [v,u,write,one])
      (by simp [v,u,write,base]) (by simp [v,u,write]) (write_same ..) (by omega)
    rw [show 4*(j+1)+1 = 1+2+1+(4*j+1) by omega]
    refine ⟨_,.again r₁₂ (by omega) (mul.seq dec) r₂ (Int.le_of_eq vz) loop,out,?_⟩
    intro a b e
    rw [keep a b e]
    simp [v,u,write,b,e]

theorem denominator_eval {r d w H W : Nat} {m : Mem}
    (zero : m 2 = 0) (one : m 3 = 1) (digits : m 31 = d) (reg : Addr H W 31)
    (bits : Cyclic.exponent r d w + Cyclic.widthConstant r + d + 4 ≤ W) :
    ∃ t, Eval H W (denominatorCmd r) m t (4*d+4) ∧
      t 11 = (Cyclic.scale (Cyclic.degree r))^d ∧
      (∀ j, j < 10 ∨ 12 < j → t j = m j) := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₁₀ : Addr H W 10 := reg.down (by decide)
  have r₁₁ : Addr H W 11 := reg.down (by decide)
  have r₁₂ : Addr H W 12 := reg.down (by decide)
  let c := Cyclic.scale (Cyclic.degree r)
  have small : c.natAbs.log2+1 ≤ Cyclic.widthConstant r := Nat.le_max_right ..
  have fit : Data W c := by unfold Data; omega
  have safe (i : Nat) (hi : i ≤ d) : Data W (c^i) :=
    Nat.le_trans (Kron.width_of_pow (Cyclic.divisor_bound r d w hi)) (by omega)
  let s₁ := write m 10 c
  let s₂ := write s₁ 11 1
  let s₃ := write s₂ 12 d
  have base : Eval H W (.op (.literal 10 c)) m s₁ 1 := .op (.literal r₁₀ fit)
  have init : Eval H W (.op (.literal 11 1)) s₁ s₂ 1 :=
    .op (.literal r₁₁ (reg.down (j:=1) (by decide)).data)
  have count := Eval.binary .add (m:=s₂) r₁₂ reg r₂ (nat_fit (N:=d) (by omega))
    (by simp [Bin.apply,s₂,s₁,write,digits,zero])
  obtain ⟨t,loop,out,keep⟩ := raise_eval (m:=s₃) (i:=0) (j:=d)
    (by simp [s₃,s₂,s₁,write,zero]) (by simp [s₃,s₂,s₁,write,one])
    (by simp [s₃,s₂,s₁,write]) (by simp [s₃,s₂,write]) (write_same ..)
    (Nat.zero_add d) reg safe (by omega)
  rw [show 4*d+4 = 1+(1+(1+(4*d+1))) by omega]
  refine ⟨_,base.seq (init.seq (count.seq loop)),out,?_⟩
  intro j hj
  rw [keep j (by omega) (by omega)]
  simp [s₃,s₂,s₁,write,show j ≠ 10 by omega,show j ≠ 11 by omega,show j ≠ 12 by omega]

end MSSC.RAM.Flow.FoldK
