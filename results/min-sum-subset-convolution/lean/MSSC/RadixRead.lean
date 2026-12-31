import MSSC.RadixReadPower
import MSSC.RadixReadDigit

/-! Decode the two consecutive coefficients for one output record.
The first division drops the lower digits of the union product. -/
namespace MSSC.RAM.Flow.Radix
open Butterfly

def read : Cmd :=
  .seq readPower
  (.seq (.op (.add 35 23 26))
  (.seq (.op (.load 35 35))
  (.seq (.op (.div 35 35 34))
        readDigits)))

theorem read_eval {n k H W src : Nat} {m : Mem} {h x : Int}
    (s : Mask.Addr n) (base : Base n k m) (fromPtr : m 23 = src)
    (toPtr : m 24 = ↑(recordAddr n 0)) (num : m 26 = ↑(offset s))
    (val : m (src+offset s) = x) (pref : m (recordAddr n (offset s)) = h)
    (hn : 0 ≤ h) (cap : target k s h 0 < (n+1)*stride k)
    (value : 0 ≤ x) (fits : Data W x) (far : recordAddr n (2^n) ≤ src)
    (last : Addr H W (src+2^n)) (high : 256*2^n ≤ H)
    (bits : 3*n+2*payload n k+14 ≤ W) :
    ∃ t l, l ≤ 48*n+16*k+192 ∧ Eval H W read m t l ∧
      (∀ b : Nat, b ≤ 1 → t (recordAddr n (offset s)+1+b) = digit n (target k s h b) x) ∧
      (∀ j, (j < 27 ∨ 37 < j) → j ≠ 7 →
        j ≠ recordAddr n (offset s)+1 → j ≠ recordAddr n (offset s)+2 → t j = m j) ∧
      t 32 = m 32 := by
  have small := offset_lt s
  have start : 64 ≤ recordAddr n (offset s) := by unfold recordAddr; omega
  have sep : recordAddr n (offset s)+2 ≤ src := by unfold recordAddr at *; omega
  have r₂₃ : Addr H W 23 := last.down (by omega)
  have r₂₆ : Addr H W 26 := last.down (by omega)
  have r₃₄ : Addr H W 34 := last.down (by omega)
  have r₃₅ : Addr H W 35 := last.down (by omega)
  have ptr : Addr H W (src+offset s) := last.down (by omega)
  have dst : Addr H W (recordAddr n (offset s)+2) := last.down (by omega)
  obtain ⟨u,l,bound,pow,cursor,den,keep⟩ :=
    readPower_eval s base toPtr num pref hn cap (dst.down (by omega)) high bits
  let u₁ := write u 35 (src+offset s : Nat)
  let u₂ := write u₁ 35 x
  let v := write u₂ 35 (x / radix n ^ target k s h 0)
  have addr := Eval.binary .add (m:=u) r₃₅ r₂₃ r₂₆ ptr.data (by
    simp [Bin.apply,keep 23 (by decide) (by decide),keep 26 (by decide) (by decide),fromPtr,num])
  have load := Eval.load (m:=u₁) r₃₅ r₃₅ ptr fits (write_same ..) (by
    rw [show u₁ (src+offset s) = u (src+offset s) from write_other (by omega) _ _,
      keep _ (by omega) (by omega),val])
  have pos : 0 < radix n ^ target k s h 0 := Int.pow_pos (radix_pos n)
  have divide := Eval.binary .div (m:=u₂) r₃₅ r₃₅ r₃₄ (quotient_data fits value pos)
    (by simp [Bin.apply,u₂,u₁,write,den])
  have unchanged (j : Nat) (hj : j ≠ 35) : v j = u j := by
    simp [v,u₂,u₁,write,hj]
  have frame (j : Nat) (hj : j < 27 ∨ j = 32 ∨ 37 < j) (ne : j ≠ 7) : v j = m j :=
    (unchanged j (by omega)).trans (keep j (by omega) ne)
  obtain ⟨t,store,digits,save⟩ := readDigits_eval (e:=target k s h 0)
    ((frame 2 (by decide) (by decide)).trans base.z)
    ((frame 3 (by decide) (by decide)).trans base.o)
    ((unchanged 28 (by decide)).trans cursor)
    ((frame 32 (by decide) (by decide)).trans base.base)
    (write_same ..) value fits start dst
  refine ⟨_,_,?_,pow.seq (addr.seq (load.seq (divide.seq store))),digits,?_,?_⟩
  · omega
  · intro j hj ne a b
    exact (save j (by omega) (by omega) a b).trans (frame j (by omega) ne)
  · exact (save 32 (by decide) (by decide) (by omega) (by omega)).trans
      (frame 32 (by decide) (by decide))

end MSSC.RAM.Flow.Radix
