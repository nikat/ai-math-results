import MSSC.BankCall
import MSSC.PackNormalize
import MSSC.SeriesWidth

/-! Recover the output pointer together with the exact span and
padded block count, both needed for the normalization pass. -/
namespace MSSC.RAM.Flow.NormalizeK
open Kron RingK FoldK BankK

variable {H W x n V u k p q s r : Nat} {m v : Mem}

private def readPower : Cmd :=
  .seq (.op (.literal 11 7))
  (.seq (.op (.sub 11 49 11)) (.op (.load 29 11)))

private theorem readPower_eval (saved : Saved v m x) (fit : Fit W v) (base : m 49 = x)
    (start : 87 ≤ x) (last : Addr H W x) :
    ∃ t, Eval H W readPower m t 3 ∧ t 29 = v 29 ∧
      (∀ j, sizeSafe j → t j = m j) := by
  have reg (j : Nat) (hj : j ≤ 49) : Addr H W j := last.down (by omega)
  have tmp := reg 11 (by decide)
  have ptr := last.down (j:=x-7) (by omega)
  let t := write m 11 7
  let a := write t 11 (x-7 : Nat)
  have e₁ : Eval H W (.op (.literal 11 7)) m t 1 :=
    .op (.literal tmp (reg 7 (by decide)).data)
  have e₂ := Eval.binary .sub (m:=t) tmp (reg 49 (by decide)) tmp ptr.data
    (by simp [Bin.apply,t,write,base] <;> omega)
  have e₃ := Eval.load (m:=a) (reg 29 (by decide)) tmp ptr fit.power (write_same ..)
    (by simp [a,t,write,show x-7 ≠ 11 by omega,saved.power])
  refine ⟨_,e₁.seq (e₂.seq e₃),write_same ..,?_⟩
  intro j hj
  unfold sizeSafe at hj
  simp [a,t,write,show j ≠ 11 by omega,show j ≠ 29 by omega]

def reloadBank (u : Nat) (_ : Factor p q s r) : Cmd :=
  .seq readPower (.seq (sizeCmd u p q s r) place)

theorem reloadBank_eval (F : Factor p q s r)
    (saved : Saved v m x) (fit : Fit W v) (power : v 29 = n)
    (base : m 49 = x) (modulus : m 46 = V) (start : 87 ≤ x)
    (last : Addr H W (origin x u V+8*span p q s r n V))
    (pos : 0 < V) (digit : 0 < u) (rank : 0 < r)
    (fits : V ≤ 2^k) (dim : Cyclic.size (2^u) ≤ 2^k)
    (bits : sizeWidth k F.widthConstant n ≤ W) :
    ∃ t l, l ≤ sizeCost k n+15 ∧ Eval H W (reloadBank u F) m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 27 = ↑(origin x u V+2*span p q s r n V : Nat) ∧
      t 48 = ↑(span p q s r n V) ∧ t 29 = n ∧
      (∀ j, sizeSafe j → t j = m j) := by
  obtain ⟨hp,hq,hs,hr,_⟩ := F.widthConstant_spec
  have dimension : max p (max q (max s r)) ≤ 2^F.widthConstant := by omega
  have lo : 80 ≤ x := by omega
  unfold origin span at last
  obtain ⟨a,read,pow,keep⟩ := readPower_eval saved fit base start (last.down (by omega))
  obtain ⟨b,l,cost,size,scratch,main,pow',_,addr,same⟩ :=
    size_eval ((keep 49 (by decide)).trans base) (pow.trans power)
      ((keep 46 (by decide)).trans modulus) pos digit rank dimension fits dim lo last bits
  obtain ⟨t,ready,_,args,frame⟩ := place_eval addr scratch main pow' lo last
  refine ⟨t,_,?_,read.seq (size.seq ready),args.1,args.2.1,args.2.2.2.1,
    (frame 48 (by decide)).trans main,(frame 29 (by decide)).trans pow',?_⟩
  · omega
  · intro j hj
    have safe : placeSafe j := by unfold placeSafe; unfold sizeSafe at hj; omega
    exact (frame j safe).trans ((same j hj).trans (keep j hj))

end MSSC.RAM.Flow.NormalizeK
