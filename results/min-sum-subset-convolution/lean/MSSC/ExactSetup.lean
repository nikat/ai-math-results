import MSSC.ExactSetupWidth

/-! Set the common radix and prime search limit, then initialize both
running products to one. The stage count is a literal in the program. -/
namespace MSSC.RAM.Flow.Exact
open MSSC.ExactFilter

private def finishSetup : Cmd :=
  .seq (.op (.add 62 59 2))
  (.seq logCmd
  (.seq (.op (.literal 61 64))
  (.seq (.op (.mul 59 61 59))
  (.seq (.op (.mul 59 59 63))
  (.seq (.op (.literal 60 1))
        (.op (.literal 61 1)))))))

def setup (J : Nat) : Cmd :=
  .seq (widthCmd J) (.seq (.op (.mul 59 56 58)) finishSetup)

variable {n β B K H W : Nat} {m : Mem}

private theorem finishSetup_eval {M d : Nat} (z : m 2 = 0) (o : m 3 = 1) (two : m 60 = 2)
    (arg : m 59 = M) (pos : 0 < M) (small : M < 2^d)
    (reg : Addr H W 63) (bits : d+d+66 ≤ W) :
    ∃ t l, l ≤ 4*d+8 ∧ Eval H W finishSetup m t l ∧ t 59 = ↑(limit M) ∧
      t 60 = 1 ∧ t 61 = 1 ∧ (∀ j, j < 59 ∨ 63 < j → t j = m j) := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₅₉ : Addr H W 59 := reg.down (by decide)
  have r₆₀ : Addr H W 60 := reg.down (by decide)
  have r₆₁ : Addr H W 61 := reg.down (by decide)
  have r₆₂ : Addr H W 62 := reg.down (by decide)
  have d₁ := (reg.down (j:=1) (by decide)).data
  have size : M.log2+1 ≤ d := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr small
  have scaled : 64*M ≤ 2^(6+d) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt small)
  have full : limit M ≤ 2^(6+d+d) := by
    rw [Nat.pow_add _ (6+d) d]
    exact Nat.mul_le_mul scaled (Nat.le_trans size (Nat.le_of_lt Nat.lt_two_pow_self))
  let s := write m 62 M
  have copy := Eval.binary .add (m:=m) r₆₂ r₅₉ r₂ (setup_pow_data (Nat.le_of_lt small) (by omega))
    (by simp [Bin.apply,arg,z])
  obtain ⟨v,run,len,keep⟩ := log_eval (m:=s) (by simp [s,write,z]) (by simp [s,write,o])
    (by simp [s,write,two]) (write_same ..) pos reg (by omega)
  have vm : v 59 = M := by rw [keep 59 (by decide) (by decide)]; simp [s,write,arg]
  let v₁ := write v 61 64
  let v₂ := write v₁ 59 (64*M : Nat)
  let v₃ := write v₂ 59 (limit M)
  let v₄ := write v₃ 60 1
  have factor : Eval H W (.op (.literal 61 64)) v v₁ 1 :=
    .op (.literal r₆₁ (setup_nat_data (N:=64) (by omega)))
  have mul := Eval.binary .mul (m:=v₁) r₅₉ r₆₁ r₅₉ (setup_pow_data scaled (by omega))
    (by simp [Bin.apply,v₁,write,vm])
  have total := Eval.binary .mul (m:=v₂) r₅₉ r₅₉ reg (setup_pow_data full (by omega))
    (by simp [Bin.apply,v₂,v₁,write,len,limit])
  have initQ : Eval H W (.op (.literal 60 1)) v₃ v₄ 1 := .op (.literal r₆₀ d₁)
  have initM : Eval H W (.op (.literal 61 1)) v₄ (write v₄ 61 1) 1 := .op (.literal r₆₁ d₁)
  refine ⟨_,_,?_,copy.seq (run.seq (factor.seq (mul.seq (total.seq (initQ.seq initM))))),
    ?_,?_,write_same ..,?_⟩
  · omega
  · simp [v₄,v₃,write]
  · simp [v₄,write]
  · intro j hj
    simp [v₄,v₃,v₂,v₁,write,show j ≠ 59 by omega,show j ≠ 60 by omega,
      show j ≠ 61 by omega,keep j (by omega) (by omega),s,show j ≠ 62 by omega]

theorem setup_eval (J : Nat) (bound : m 56 = B) (size : m 57 = K)
    (posB : 0 < B) (posK : 0 < K) (hk : K ≤ 2^n) (hb : B ≤ n+β+10)
    (reg : Addr H W 63) (bits : 100*(n+β+J+10) ≤ W) :
    ∃ t l, l ≤ 100*(n+β+J+10) ∧ Eval H W (setup J) m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 58 = ↑(2^bitWidth J K : Nat) ∧ t 59 = ↑(limit (B*2^bitWidth J K)) ∧
      t 60 = 1 ∧ t 61 = 1 ∧ (∀ j, j ≠ 2 → j ≠ 3 → j < 58 ∨ 63 < j → t j = m j) := by
  have r₅₆ : Addr H W 56 := reg.down (by decide)
  have r₅₈ : Addr H W 58 := reg.down (by decide)
  have r₅₉ : Addr H W 59 := reg.down (by decide)
  let w := bitWidth J K
  have len : K.log2 ≤ n :=
    Nat.le_of_lt_succ ((Nat.log2_lt (Nat.ne_of_gt posK)).mpr (by rw [Nat.pow_succ]; omega))
  have width : w ≤ n+4 := by
    have := Nat.div_le_self (K.log2+1) J
    unfold w bitWidth
    omega
  have small : B*2^w < 2^(B+w) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
  obtain ⟨u,l,cost,run,z,o,rad,two,keep⟩ := width_eval J size posK hk reg (by omega)
  have ub := (keep 56 (by decide) (by decide) (by decide)).trans bound
  let v := write u 59 (B*2^w : Nat)
  have mul := Eval.binary .mul (m:=u) r₅₉ r₅₆ r₅₈
    (setup_pow_data (Nat.le_of_lt small) (by omega))
    (by rw [Bin.apply,ub,rad,Int.natCast_mul])
  obtain ⟨t,r,cap,finish,out,q,den,save⟩ := finishSetup_eval (m:=v)
    (by simp [v,write,z]) (by simp [v,write,o]) (by simp [v,write,two])
    (write_same ..) (Nat.mul_pos posB (Nat.two_pow_pos _)) small reg (by omega)
  have frame (j : Nat) (h : j < 59 ∨ 63 < j) : t j = u j :=
    (save j h).trans (write_other (by omega) _ _)
  refine ⟨_,_,?_,run.seq (mul.seq finish),(frame 2 (by decide)).trans z,
    (frame 3 (by decide)).trans o,(frame 58 (by decide)).trans rad,out,q,den,?_⟩
  · omega
  · intro j a b hj
    exact (frame j (by omega)).trans (keep j a b hj)

end MSSC.RAM.Flow.Exact
