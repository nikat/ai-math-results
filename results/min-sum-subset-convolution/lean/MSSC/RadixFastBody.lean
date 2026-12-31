import MSSC.RadixPower

/-! One iteration of binary powering. Register 33 holds the remaining
exponent. The low bit in register 29 controls the accumulator update. -/
namespace MSSC.RAM.Flow.Radix

private def multiplyOdd : Cmd := .branch 29 2 (.op (.mul 34 34 7)) .skip

def fastStep : Cmd :=
  .seq (.op (.div 30 33 4))
  (.seq (.op (.add 29 30 30))
  (.seq (.op (.sub 29 33 29))
  (.seq multiplyOdd
  (.seq (.op (.mul 7 7 7))
        (.op (.add 33 30 2))))))

variable {H W r a b : Nat} {m : Mem}

private theorem power_fits {d : Nat} (bits : d+2 ≤ W) : Data W ((2:Int)^d) := by
  have bound : ((2:Int)^d).natAbs ≤ 2^d := by rw [Int.natAbs_pow]; exact Nat.le_refl _
  exact Nat.le_trans (Kron.width_of_pow bound) bits

private theorem multiplyOdd_eval (z : m 2 = 0) (rem : m 29 = ↑(r%2 : Nat))
    (acc : m 34 = (2:Int)^a) (base : m 7 = (2:Int)^b)
    (reg : Addr H W 34) (bits : a+b+2 ≤ W) :
    ∃ t l, l ≤ 3 ∧ Eval H W multiplyOdd m t l ∧ t 34 = (2:Int)^(a+r%2*b) ∧
      (∀ j, j ≠ 34 → t j = m j) := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₇ : Addr H W 7 := reg.down (by decide)
  have r₂₉ : Addr H W 29 := reg.down (by decide)
  rcases (show r%2 = 0 ∨ r%2 = 1 by omega) with even | odd
  · exact ⟨m,1,by decide,.elseNonpos r₂₉ (by omega) (.skip _),
      by simpa [even] using acc,fun _ _ => rfl⟩
  · have mul := Eval.binary .mul (m:=m) reg reg r₇ (power_fits bits)
      (by simp [Bin.apply,acc,base,Int.pow_add])
    refine ⟨_,3,by decide,.thenPos r₂₉ (by omega) mul r₂ (by simp [write,z]),?_,?_⟩
    · simp [odd]
    · exact fun j ne => write_other ne _ _

theorem fastStep_eval (z : m 2 = 0) (two : m 4 = 2) (num : m 33 = r)
    (acc : m 34 = (2:Int)^a) (base : m 7 = (2:Int)^b)
    (reg : Addr H W 34) (small : r+2 ≤ W) (bits : a+b+2 ≤ W) (square : b+b+2 ≤ W) :
    ∃ t l, l ≤ 8 ∧ Eval H W fastStep m t l ∧ t 33 = ↑(r/2 : Nat) ∧
      t 34 = (2:Int)^(a+r%2*b) ∧ t 7 = (2:Int)^(b+b) ∧
      (∀ j, (j ≤ 28 ∨ j = 32 ∨ 34 < j) → j ≠ 7 → t j = m j) := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₄ : Addr H W 4 := reg.down (by decide)
  have r₇ : Addr H W 7 := reg.down (by decide)
  have r₂₉ : Addr H W 29 := reg.down (by decide)
  have r₃₀ : Addr H W 30 := reg.down (by decide)
  have r₃₃ : Addr H W 33 := reg.down (by decide)
  have half : Data W (r/2 : Nat) := nat_data (by omega)
  have dbl : Data W (2*(r/2) : Nat) := nat_data (by omega)
  have low : Data W (r%2 : Nat) := nat_data (by omega)
  let s₁ := write m 30 (r/2 : Nat)
  let s₂ := write s₁ 29 (2*(r/2) : Nat)
  let s₃ := write s₂ 29 (r%2 : Nat)
  have div := Eval.binary .div (m:=m) r₃₀ r₃₃ r₄ half
    (by rw [Bin.apply,num,two,Int.natCast_ediv]; rfl)
  have add := Eval.binary .add (m:=s₁) r₂₉ r₃₀ r₃₀ dbl
    (by rw [Bin.apply,Nat.two_mul,Int.natCast_add]; rfl)
  have sub := Eval.binary .sub (m:=s₂) r₂₉ r₃₃ r₂₉ low
    (by simp [Bin.apply,s₂,s₁,write,num]; omega)
  have keep (j : Nat) (h₁ : j ≠ 29) (h₂ : j ≠ 30) : s₃ j = m j := by
    simp [s₃,s₂,s₁,write,h₁,h₂]
  obtain ⟨u,l,bound,mul,updated,save⟩ := multiplyOdd_eval (r:=r)
    ((keep 2 (by decide) (by decide)).trans z) (write_same ..)
    ((keep 34 (by decide) (by decide)).trans acc)
    ((keep 7 (by decide) (by decide)).trans base) reg bits
  have u₇ := (save 7 (by decide)).trans ((keep 7 (by decide) (by decide)).trans base)
  have u₂ := (save 2 (by decide)).trans ((keep 2 (by decide) (by decide)).trans z)
  have u₃₀ : u 30 = ↑(r/2 : Nat) := by rw [save 30 (by decide)]; simp [s₃,s₂,s₁,write]
  let v := write u 7 ((2:Int)^(b+b))
  have sq := Eval.binary .mul (m:=u) r₇ r₇ r₇ (power_fits square)
    (by simp [Bin.apply,u₇,Int.pow_add])
  have copy := Eval.binary .add (m:=v) r₃₃ r₃₀ r₂ half
    (by simp [Bin.apply,v,write,u₃₀,u₂])
  refine ⟨_,_,?_,div.seq (add.seq (sub.seq (mul.seq (sq.seq copy)))),write_same ..,?_,?_,?_⟩
  · omega
  · simp [v,write,updated]
  · simp [v,write]
  · intro j hj ne
    rw [write_other (show j ≠ 33 by omega),show v j = u j from write_other ne _ _,
      save j (by omega),keep j (by omega) (by omega)]

theorem fastInvariant (a r b : Nat) :
    (a+r%2*b)+r/2*(b+b) = a+r*b := by
  rw [Nat.add_assoc,Nat.mul_add,←Nat.add_mul,←Nat.add_mul,
    show r%2+(r/2+r/2) = r by omega]

end MSSC.RAM.Flow.Radix
