import MSSC.RadixLayout
import MSSC.RadixFast

/-!
Encode one scaled word. The population count gives the high part of
the key. Multiplication by 2n+1 converts the radix exponent to a binary
exponent for the binary powering loop. The source is below the destination
array. Register 32 retains the radix for subsequent passes.
-/
namespace MSSC.RAM.Flow.Radix
open Suffix Butterfly

private def exponent : Cmd :=
  .seq (.op (.add 28 23 26))
  (.seq (.op (.load 29 28))
  (.seq (.op (.mul 30 27 6))
  (.seq (.op (.add 31 30 29))
        (.op (.mul 33 5 31)))))

def encode : Cmd :=
  .seq pop
  (.seq exponent
  (.seq fastPower
  (.seq (.op (.add 35 24 26))
        (.op (.store 35 34)))))

variable {n β k H W src dst : Nat} {m : Mem} {f : Table n}

private theorem exponent_eval (a : Mask.Addr n) (base : Base n k m)
    (fromPtr : m 23 = src) (num : m 26 = ↑(offset a)) (wt : m 27 = ↑(weight a))
    (val : m (src+offset a) = Scale.word β k f (ix a)) (far : 64 ≤ src)
    (last : Addr H W (src+2^n)) (bits : payload n k + 2 ≤ W) :
    ∃ t, Eval H W exponent m t 5 ∧ t 33 = ↑((2*n+1)*key β k f a : Nat) ∧
      (∀ j, j < 28 ∨ j = 32 ∨ 33 < j → t j = m j) := by
  have positive := Nat.two_pow_pos n
  have r₅ : Addr H W 5 := last.down (by omega)
  have r₆ : Addr H W 6 := last.down (by omega)
  have r₂₃ : Addr H W 23 := last.down (by omega)
  have r₂₆ : Addr H W 26 := last.down (by omega)
  have r₂₇ : Addr H W 27 := last.down (by omega)
  have r₂₈ : Addr H W 28 := last.down (by omega)
  have r₂₉ : Addr H W 29 := last.down (by omega)
  have r₃₀ : Addr H W 30 := last.down (by omega)
  have r₃₁ : Addr H W 31 := last.down (by omega)
  have r₃₃ : Addr H W 33 := last.down (by omega)
  have ptr : Addr H W (src+offset a) := last.down (by have := offset_lt a; omega)
  have hd := (word_range β k f (ix a)).1
  have hv := Int.toNat_of_nonneg hd
  have keyCap := Nat.le_of_lt (key_lt β k f a)
  have keyLen := Nat.le_trans keyCap (payload_ge n k)
  have cap := payload_exp n k keyCap
  have keyFit : Data W (key β k f a : Int) := nat_data (by omega)
  have expFit : Data W ((2*n+1)*key β k f a : Nat) := nat_data (by omega)
  rw [key] at keyLen
  have wtFit : Data W (weight a * stride k : Nat) := nat_data (by omega)
  have valFit : Data W (Scale.word β k f (ix a)) := by
    rw [←hv]
    exact nat_data (by omega)
  let s₁ := write m 28 (src+offset a : Nat)
  let s₂ := write s₁ 29 (Scale.word β k f (ix a))
  let s₃ := write s₂ 30 (weight a * stride k : Nat)
  let s₄ := write s₃ 31 (key β k f a)
  have e₁ := Eval.binary .add (m:=m) r₂₈ r₂₃ r₂₆ ptr.data
    (by simp [Bin.apply,fromPtr,num])
  have e₂ := Eval.load (m:=s₁) r₂₉ r₂₈ ptr valFit (write_same ..)
    (by simp [s₁,write,show src+offset a ≠ 28 by omega,val])
  have e₃ := Eval.binary .mul (m:=s₂) r₃₀ r₂₇ r₆ wtFit
    (by simp [Bin.apply,s₂,s₁,write,wt,base.spacing])
  have e₄ := Eval.binary .add (m:=s₃) r₃₁ r₃₀ r₂₉ keyFit
    (by simp [Bin.apply,s₃,s₂,write,key,hv])
  have e₅ := Eval.binary .mul (m:=s₄) r₃₃ r₅ r₃₁ expFit
    (by simp [Bin.apply,s₄,s₃,s₂,s₁,write,base.scale])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),write_same ..,?_⟩
  intro j hj
  simp [s₄,s₃,s₂,s₁,write,show j ≠ 28 by omega,show j ≠ 29 by omega,
    show j ≠ 30 by omega,show j ≠ 31 by omega,show j ≠ 33 by omega]

theorem encode_eval (a : Mask.Addr n) (base : Base n k m)
    (fromPtr : m 23 = src) (toPtr : m 24 = dst) (num : m 26 = ↑(offset a))
    (val : m (src+offset a) = Scale.word β k f (ix a)) (far : 64 ≤ src)
    (sep : src+2^n ≤ dst) (last : Addr H W (dst+2^n)) (high : 256*2^n ≤ H)
    (bits : 3*n+2*payload n k+14 ≤ W) :
    ∃ t l, l ≤ 48*n+16*k+128 ∧ Eval H W encode m t l ∧
      t (dst+offset a) = radix n ^ key β k f a ∧
      (∀ j, (j < 27 ∨ 37 < j) → j ≠ 7 → j ≠ dst+offset a → t j = m j) ∧
      t 32 = m 32 := by
  have positive := Nat.two_pow_pos n
  have r₂₄ : Addr H W 24 := last.down (by omega)
  have r₂₆ : Addr H W 26 := last.down (by omega)
  have r₃₄ : Addr H W 34 := last.down (by omega)
  have r₃₅ : Addr H W 35 := last.down (by omega)
  have ptr : Addr H W (dst+offset a) := last.down (by have := offset_lt a; omega)
  have cap := payload_exp n k (Nat.le_of_lt (key_lt β k f a))
  obtain ⟨s,scan,wt,keep⟩ := pop_exact a base.sz base.z base.o base.two num high (W:=W) (by omega)
  have sb : Base n k s := base.frame (fun j hj => keep j (by omega))
  obtain ⟨u,calcExp,ex,save⟩ := exponent_eval a sb
    ((keep 23 (by decide)).trans fromPtr) ((keep 26 (by decide)).trans num) wt
    ((keep (src+offset a) (by omega)).trans val) far (last.down (by omega)) (by omega)
  obtain ⟨v,_,time,pow,out,rest⟩ := fastPower_eval ((save 2 (by decide)).trans sb.z)
    ((save 3 (by decide)).trans sb.o) ((save 4 (by decide)).trans sb.two) ex r₃₄ cap bits
  have frame (j : Nat) (hj : j < 27 ∨ j = 32 ∨ 37 < j) (ne : j ≠ 7) : v j = m j := by
    rw [rest j (by omega) ne,save j (by omega),keep j (by omega)]
  have value : v 34 = radix n ^ key β k f a := by rw [out,radix,←Int.pow_mul]
  have fit : Data W (radix n ^ key β k f a) := by
    have bound := encoded_small β k f a
    rw [encoded,Cube.atMask_init] at bound
    exact Nat.le_trans (Kron.width_of_pow bound) (by omega)
  let t := write v 35 (dst+offset a : Nat)
  have addr := Eval.binary .add (m:=v) r₃₅ r₂₄ r₂₆ ptr.data (by
    simp [Bin.apply,frame 24 (by decide) (by decide),
      frame 26 (by decide) (by decide),toPtr,num])
  have store := Eval.store (m:=t) r₃₅ r₃₄ ptr fit (write_same ..) (by simp [t,write,value])
  refine ⟨_,_,?_,scan.seq (calcExp.seq (pow.seq (addr.seq store))),write_same ..,?_,?_⟩
  · omega
  · intro j hj ne away
    rw [write_other away,show t j = v j from write_other (by omega) _ _,frame j (by omega) ne]
  · rw [write_other (show 32 ≠ dst+offset a by omega),
      show t 32 = v 32 from write_other (by decide) _ _,frame 32 (by decide) (by decide)]

end MSSC.RAM.Flow.Radix
