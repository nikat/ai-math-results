import MSSC.ExactBits
import MSSC.ExactSetupLog

/-! Compute the common stage radix from the largest cell size in 57.
Only registers 2, 3 and 58 through 63 are available for setup. -/
namespace MSSC.RAM.Flow.Exact
open MSSC.ExactFilter

variable {n J K H W : Nat} {m : Mem}

private def double : Cmd := .seq (.op (.add 58 58 58)) (.op (.sub 63 63 3))

private theorem double_eval {r a : Nat} (z : m 2 = 0) (o : m 3 = 1)
    (arg : m 63 = r) (acc : m 58 = ↑(2^a : Nat))
    (reg : Addr H W 63) (bits : a+r+2 ≤ W) :
    ∃ t, Eval H W (.loop 63 2 double) m t (4*r+1) ∧ t 58 = ↑(2^(a+r) : Nat) ∧
      (∀ j, j ≠ 58 → j ≠ 63 → t j = m j) := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₃ : Addr H W 3 := reg.down (by decide)
  have r₅₈ : Addr H W 58 := reg.down (by decide)
  induction r generalizing a m with
  | zero => exact ⟨m,.done reg (by omega),acc,fun _ _ _ => rfl⟩
  | succ r ih =>
    let u := write m 58 (2^(a+1) : Nat)
    let v := write u 63 r
    have fit : Data W (2^(a+1) : Nat) := setup_pow_data (Nat.le_refl _) (by omega)
    have add := Eval.binary .add (m:=m) r₅₈ r₅₈ r₅₈ fit
      (by rw [Bin.apply,acc,Nat.pow_succ,Nat.mul_two,Int.natCast_add])
    have sub := Eval.binary .sub (m:=u) reg reg r₃ (setup_nat_data (N:=r) (by omega))
      (by simp [Bin.apply,u,write,arg,o])
    have vz : v 2 = 0 := by simp [v,u,write,z]
    obtain ⟨t,loop,out,save⟩ := ih (a:=a+1) vz (by simp [v,u,write,o]) (write_same ..)
      (by simp [v,u,write]) (by omega)
    refine ⟨t,?_,?_,?_⟩
    · rw [show 4*(r+1)+1 = 1+2+1+(4*r+1) by omega]
      exact .again reg (by omega) (add.seq sub) r₂ (Int.le_of_eq vz) loop
    · rw [out,show a+1+r = a+(r+1) by omega]
    · intro j b c
      rw [save j b c]
      simp [v,u,write,b,c]

private def widthPower (J : Nat) : Cmd :=
  .seq (.op (.literal 61 J))
  (.seq (.op (.div 63 63 61))
  (.seq (.op (.literal 61 3))
  (.seq (.op (.add 63 63 61))
  (.seq (.op (.literal 58 1))
        (.loop 63 2 double)))))

private theorem widthPower_eval (z : m 2 = 0) (o : m 3 = 1)
    (arg : m 63 = ↑(K.log2+1 : Nat)) (reg : Addr H W 63) (bits : K.log2+J+8 ≤ W) :
    ∃ t, Eval H W (widthPower J) m t (4*bitWidth J K+6) ∧
      t 58 = ↑(2^bitWidth J K : Nat) ∧
      (∀ j, j ≠ 58 → j ≠ 61 → j ≠ 63 → t j = m j) := by
  have r₅₈ : Addr H W 58 := reg.down (by decide)
  have r₆₁ : Addr H W 61 := reg.down (by decide)
  have size := Nat.div_le_self (K.log2+1) J
  have width : bitWidth J K ≤ K.log2+4 := by unfold bitWidth; omega
  let s₁ := write m 61 J
  let s₂ := write s₁ 63 ((K.log2+1)/J : Nat)
  let s₃ := write s₂ 61 3
  let s₄ := write s₃ 63 (bitWidth J K)
  let s₅ := write s₄ 58 1
  have set : Eval H W (.op (.literal 61 J)) m s₁ 1 :=
    .op (.literal r₆₁ (setup_nat_data (by omega)))
  have div := Eval.binary .div (m:=s₁) reg reg r₆₁
    (setup_nat_data (N:=(K.log2+1)/J) (by omega))
    (by rw [Bin.apply,Int.natCast_ediv]; simp [s₁,write,arg])
  have three : Eval H W (.op (.literal 61 3)) s₂ s₃ 1 :=
    .op (.literal r₆₁ (reg.down (j:=3) (by decide)).data)
  have add := Eval.binary .add (m:=s₃) reg reg r₆₁
    (setup_nat_data (N:=bitWidth J K) (by omega)) (by simp [Bin.apply,s₃,s₂,write,bitWidth])
  have one : Eval H W (.op (.literal 58 1)) s₄ s₅ 1 :=
    .op (.literal r₅₈ (reg.down (j:=1) (by decide)).data)
  have keep (j : Nat) (a : j ≠ 58) (b : j ≠ 61) (c : j ≠ 63) : s₅ j = m j := by
    simp [s₅,s₄,s₃,s₂,s₁,write,a,b,c]
  obtain ⟨t,loop,out,save⟩ := double_eval (a:=0) (r:=bitWidth J K)
    ((keep 2 (by decide) (by decide) (by decide)).trans z)
    ((keep 3 (by decide) (by decide) (by decide)).trans o)
    (by simp [s₅,s₄,write]) (by simp [s₅]) reg (by omega)
  rw [Nat.zero_add] at out
  rw [show 4*bitWidth J K+6 = 1+(1+(1+(1+(1+(4*bitWidth J K+1))))) by omega]
  exact ⟨_,set.seq (div.seq (three.seq (add.seq (one.seq loop)))),out,
    fun j a b c => (save j a c).trans (keep j a b c)⟩

def widthCmd (J : Nat) : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.literal 60 2))
  (.seq (.op (.add 62 57 2))
  (.seq logCmd (widthPower J)))))

theorem width_eval (J : Nat) (arg : m 57 = K) (pos : 0 < K) (hk : K ≤ 2^n)
    (reg : Addr H W 63) (bits : n+J+8 ≤ W) :
    ∃ t l, l ≤ 8*n+32 ∧ Eval H W (widthCmd J) m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 58 = ↑(2^bitWidth J K : Nat) ∧ t 60 = 2 ∧
      (∀ j, j ≠ 2 → j ≠ 3 → j < 58 ∨ 63 < j → t j = m j) := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₃ : Addr H W 3 := reg.down (by decide)
  have r₅₇ : Addr H W 57 := reg.down (by decide)
  have r₆₀ : Addr H W 60 := reg.down (by decide)
  have r₆₂ : Addr H W 62 := reg.down (by decide)
  have size : K.log2 ≤ n :=
    Nat.le_of_lt_succ ((Nat.log2_lt (Nat.ne_of_gt pos)).mpr (by rw [Nat.pow_succ]; omega))
  have width : bitWidth J K ≤ n+4 := by
    have := Nat.div_le_self (K.log2+1) J
    unfold bitWidth
    omega
  let s₁ := write m 2 0
  let s₂ := write s₁ 3 1
  let s₃ := write s₂ 60 2
  let s₄ := write s₃ 62 K
  have zero : Eval H W (.op (.literal 2 0)) m s₁ 1 :=
    .op (.literal r₂ (reg.down (j:=0) (by decide)).data)
  have one : Eval H W (.op (.literal 3 1)) s₁ s₂ 1 :=
    .op (.literal r₃ (reg.down (j:=1) (by decide)).data)
  have two : Eval H W (.op (.literal 60 2)) s₂ s₃ 1 := .op (.literal r₆₀ r₂.data)
  have copy := Eval.binary .add (m:=s₃) r₆₂ r₅₇ r₂ (setup_pow_data hk (by omega))
    (by simp [Bin.apply,s₃,s₂,s₁,write,arg])
  have z : s₄ 2 = 0 := by simp [s₄,s₃,s₂,s₁,write]
  have o : s₄ 3 = 1 := by simp [s₄,s₃,s₂,write]
  obtain ⟨v,run,len,keep⟩ := log_eval z o (by simp [s₄,s₃,write]) (write_same ..)
    pos reg (by omega)
  obtain ⟨t,pow,out,save⟩ := widthPower_eval (J:=J)
    ((keep 2 (by decide) (by decide)).trans z)
    ((keep 3 (by decide) (by decide)).trans o) len reg (by omega)
  have frame (j : Nat) (hj : j < 58 ∨ j = 60 ∨ 63 < j) : t j = s₄ j :=
    (save j (by omega) (by omega) (by omega)).trans (keep j (by omega) (by omega))
  refine ⟨_,_,?_,zero.seq (one.seq (two.seq (copy.seq (run.seq pow)))),
    (frame 2 (by decide)).trans z,(frame 3 (by decide)).trans o,out,?_,?_⟩
  · omega
  · rw [frame 60 (by decide)]
    simp [s₄,s₃,write]
  · intro j a b h
    rw [frame j (by omega)]
    simp [s₄,s₃,s₂,s₁,write,a,b,show j ≠ 60 by omega,show j ≠ 62 by omega]

end MSSC.RAM.Flow.Exact
