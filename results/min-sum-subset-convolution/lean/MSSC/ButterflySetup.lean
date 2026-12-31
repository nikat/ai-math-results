import MSSC.FlowStep

/-! Initialize one butterfly stage by halving the block count and
resetting its cursor. After all blocks, double the block length and
decrement the remaining number of stages. -/
namespace MSSC.RAM.Flow.Butterfly

def setup : Cmd :=
  .seq (.op (.div 13 13 14))
    (.seq (.op (.add 16 13 2)) (.op (.add 18 10 2)))

def finish : Cmd :=
  .seq (.op (.add 12 12 12)) (.op (.sub 11 11 3))

theorem setup_eval {H W p r : Nat} {m : Mem}
    (z : m 2 = 0) (two : m 14 = 2) (pos : m 10 = p)
    (cnt : m 13 = ↑(2^(r+1) : Nat)) (far : 64 ≤ p)
    (addr : Addr H W p) (num : Addr H W (2^r)) :
    ∃ t, Eval H W setup m t 3 ∧ t 13 = ↑(2^r : Nat) ∧ t 16 = ↑(2^r : Nat) ∧ t 18 = p ∧
      (∀ j, j ≠ 13 → j ≠ 16 → j ≠ 18 → t j = m j) := by
  have a₂ : Addr H W 2 := addr.down (by omega)
  have a₁₀ : Addr H W 10 := addr.down (by omega)
  have a₁₃ : Addr H W 13 := addr.down (by omega)
  have a₁₄ : Addr H W 14 := addr.down (by omega)
  have a₁₆ : Addr H W 16 := addr.down (by omega)
  have a₁₈ : Addr H W 18 := addr.down (by omega)
  have half := Eval.binary .div (m:=m) a₁₃ a₁₃ a₁₄ num.data (by
    simp only [Bin.apply,cnt,two,Nat.pow_succ]
    omega)
  let m₁ := write m 13 (↑(2^r : Nat))
  have copy := Eval.binary .add (m:=m₁) a₁₆ a₁₃ a₂ num.data (by
    simp [m₁,write,Bin.apply,z])
  let m₂ := write m₁ 16 (↑(2^r : Nat))
  have reset := Eval.binary .add (m:=m₂) a₁₈ a₁₀ a₂ addr.data (by
    simp [m₂,m₁,write,Bin.apply,z,pos])
  refine ⟨_,half.seq (copy.seq reset),by simp [m₂,m₁,write],by simp [m₂,write],by simp,?_⟩
  intro j ne₁₃ ne₁₆ ne₁₈
  simp [m₂,m₁,write,ne₁₃,ne₁₆,ne₁₈]

theorem finish_eval {H W r d : Nat} {m : Mem} (o : m 3 = 1)
    (rem : m 11 = ↑(r+1 : Nat)) (size : m 12 = ↑(2^d : Nat))
    (reg : Addr H W 12) (num : Addr H W r) (len : Addr H W (2^(d+1))) :
    ∃ t, Eval H W finish m t 2 ∧ t 11 = r ∧ t 12 = ↑(2^(d+1) : Nat) ∧
      (∀ j, j ≠ 11 → j ≠ 12 → t j = m j) := by
  have a₃ : Addr H W 3 := reg.down (by decide)
  have a₁₁ : Addr H W 11 := reg.down (by decide)
  have twice := Eval.binary .add (m:=m) reg reg reg len.data (by
    simp only [Bin.apply,size,Nat.pow_succ,Nat.mul_two,Int.natCast_add])
  let m₁ := write m 12 (↑(2^(d+1) : Nat))
  have dec := Eval.binary .sub (m:=m₁) a₁₁ a₁₁ a₃ num.data (by
    simp [m₁,write,Bin.apply,rem,o])
  refine ⟨_,twice.seq dec,by simp,by simp [m₁,write],?_⟩
  intro j ne₁₁ ne₁₂
  simp [m₁,write,ne₁₁,ne₁₂]

end MSSC.RAM.Flow.Butterfly
