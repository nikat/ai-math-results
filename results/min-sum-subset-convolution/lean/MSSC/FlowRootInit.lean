import MSSC.FlowRootBase

/-! Initialize the interval [0,q+1) and record its length minus one
in register 15. Both subtractions fit even at the last interval. -/
namespace MSSC.RAM.Flow.Root

private theorem fits_word {w W : Nat} (bits : 2*w+4 ≤ W) {v : Int}
    (h : v.natAbs ≤ 2^w) : Data W v :=
  Nat.le_trans (Kron.width_of_pow h) (by omega)

theorem condition_eval {m : Mem} {q a b w H W : Nat}
    (z : m 3 = 0) (o : m 5 = 1) (two : m 7 = 2) (arg : m 9 = q)
    (low : m 11 = a) (high : m 13 = b) (reg : Addr H W 19)
    (bits : 2*w+4 ≤ W) (ab : a < b) (upper : b ≤ 2^w) :
    ∃ t, Eval H W condition m t 2 ∧ Same m t ∧ Inv t q a b := by
  have r₅ : Addr H W 5 := reg.down (by decide)
  have r₁₁ : Addr H W 11 := reg.down (by decide)
  have r₁₃ : Addr H W 13 := reg.down (by decide)
  have r₁₅ : Addr H W 15 := reg.down (by decide)
  have val : Data W ((b : Int)-a) := fits_word bits (by omega)
  have dec : Data W ((b : Int)-a-1) := fits_word bits (by omega)
  let u := write m 15 ((b : Int)-a)
  have e₁ := Eval.binary .sub (m:=m) r₁₅ r₁₃ r₁₁ val (by simp [Bin.apply,high,low])
  have e₂ := Eval.binary .sub (m:=u) r₁₅ r₁₅ r₅ dec (by simp [Bin.apply,u,write,o])
  refine ⟨_,e₁.seq e₂,?_,?_⟩
  · intro i _ _ h _ _
    simp [u,write,h]
  · constructor <;> simp [u,write,z,o,two,arg,low,high]

theorem init_eval {m : Mem} {q w H W : Nat}
    (z : m 3 = 0) (o : m 5 = 1) (two : m 7 = 2) (arg : m 9 = q)
    (reg : Addr H W 19) (bits : 2*w+4 ≤ W) (small : q < 2^w) :
    ∃ t, Eval H W init m t 4 ∧ Same m t ∧ Inv t q 0 (q+1) := by
  have r₅ : Addr H W 5 := reg.down (by decide)
  have r₉ : Addr H W 9 := reg.down (by decide)
  have r₁₁ : Addr H W 11 := reg.down (by decide)
  have r₁₃ : Addr H W 13 := reg.down (by decide)
  let u := write m 11 0
  let v := write u 13 ((q+1 : Nat) : Int)
  have e₁ : Eval H W (.op (.literal 11 0)) m u 1 :=
    .op (.literal r₁₁ (fits_word bits (Nat.zero_le _)))
  have val : Data W ((q+1 : Nat) : Int) := fits_word bits small
  have e₂ := Eval.binary .add (m:=u) r₁₃ r₉ r₅ val (by simp [Bin.apply,u,write,arg,o])
  obtain ⟨t,cond,same,inv⟩ := condition_eval (m:=v) (q:=q) (a:=0) (b:=q+1)
    (by simp [v,u,write,z]) (by simp [v,u,write,o]) (by simp [v,u,write,two])
    (by simp [v,u,write,arg]) (by simp [v,u,write]) (by simp [v])
    reg bits (Nat.succ_pos _) small
  refine ⟨t,e₁.seq (e₂.seq cond),?_,inv⟩
  intro i a b c d e
  rw [same i a b c d e]
  simp [v,u,write,a,b]

end MSSC.RAM.Flow.Root
