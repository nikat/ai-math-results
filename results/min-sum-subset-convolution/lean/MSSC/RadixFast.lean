import MSSC.RadixFastBody
import MSSC.RadixFuel

/-! Right-to-left binary powering. The loop invariant is a + r*b = e
for accumulator 2^a, remaining exponent r and current power 2^b.
Even the final squaring has exponent at most 2*e. -/
namespace MSSC.RAM.Flow.Radix

def fastPower : Cmd :=
  .seq (.op (.add 34 3 2))
  (.seq (.op (.add 7 4 2))
        (.loop 33 2 fastStep))

private theorem fastLoop_eval {H W e a r b : Nat} {m : Mem} (fuel : Nat)
    (z : m 2 = 0) (two : m 4 = 2) (num : m 33 = r) (acc : m 34 = (2:Int)^a)
    (base : m 7 = (2:Int)^b) (reg : Addr H W 34) (bits : 2*e+2 ≤ W)
    (inv : a+r*b = e) (small : r+2 ≤ W) (bound : r < 2^fuel) :
    ∃ t l, l ≤ 10*fuel+1 ∧ Eval H W (.loop 33 2 fastStep) m t l ∧
      t 34 = (2:Int)^e ∧
      (∀ j, (j ≤ 28 ∨ j = 32 ∨ 34 < j) → j ≠ 7 → t j = m j) := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₃₃ : Addr H W 33 := reg.down (by decide)
  induction fuel generalizing a r b m with
  | zero =>
    have done : r = 0 := by omega
    simp [done] at inv
    exact ⟨m,1,by decide,.done r₃₃ (by omega),inv ▸ acc,fun _ _ _ => rfl⟩
  | succ fuel ih =>
    by_cases done : r = 0
    · simp [done] at inv
      exact ⟨m,1,by omega,.done r₃₃ (by omega),inv ▸ acc,fun _ _ _ => rfl⟩
    have factor : b ≤ r*b := Nat.le_mul_of_pos_left b (by omega)
    have next : r/2 < 2^fuel := by rw [Nat.pow_succ] at bound; omega
    obtain ⟨u,l,cost,step,cnt,updated,squared,keep⟩ :=
      fastStep_eval z two num acc base reg small (by omega) (by omega)
    have uz := (keep 2 (by decide) (by decide)).trans z
    have utwo := (keep 4 (by decide) (by decide)).trans two
    obtain ⟨t,l',cost',loop,out,save⟩ := ih uz utwo cnt updated squared
      ((fastInvariant a r b).trans inv) (by omega) next
    refine ⟨_,_,?_,.again r₃₃ (by omega) step r₂ (Int.le_of_eq uz) loop,out,
      fun j hj ne => (save j hj ne).trans (keep j hj ne)⟩
    omega

theorem fastPower_eval {H W e n k : Nat} {m : Mem}
    (z : m 2 = 0) (o : m 3 = 1) (two : m 4 = 2) (num : m 33 = e)
    (reg : Addr H W 34) (cap : e ≤ payload n k) (bits : 3*n+2*payload n k+14 ≤ W) :
    ∃ t l, l ≤ 32*n+16*k+100 ∧ Eval H W fastPower m t l ∧ t 34 = (2:Int)^e ∧
      (∀ j, (j ≤ 28 ∨ j = 32 ∨ 34 < j) → j ≠ 7 → t j = m j) := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₃ : Addr H W 3 := reg.down (by decide)
  have r₄ : Addr H W 4 := reg.down (by decide)
  have r₇ : Addr H W 7 := reg.down (by decide)
  let u := write m 34 1
  let v := write u 7 2
  have init := Eval.binary .add (m:=m) reg r₃ r₂ (reg.down (j:=1) (by decide)).data
    (by simp [Bin.apply,o,z])
  have set := Eval.binary .add (m:=u) r₇ r₄ r₂ r₂.data
    (by simp [Bin.apply,u,write,two,z])
  have hold (j : Nat) (hj : j ≠ 34) (ne : j ≠ 7) : v j = m j := by simp [v,u,write,hj,ne]
  obtain ⟨t,l,cost,loop,out,keep⟩ := fastLoop_eval (a:=0) (b:=1) (e:=e) (2*n+k+6)
    ((hold 2 (by decide) (by decide)).trans z) ((hold 4 (by decide) (by decide)).trans two)
    ((hold 33 (by decide) (by decide)).trans num) (by simp [v,u,write]) (by simp [v])
    reg (by omega) (by simp) (by omega) (Nat.lt_of_le_of_lt cap (payload_lt n k))
  refine ⟨_,_,?_,init.seq (set.seq loop),out,
    fun j hj ne => (keep j hj ne).trans (hold j (by omega) ne)⟩
  omega

end MSSC.RAM.Flow.Radix
