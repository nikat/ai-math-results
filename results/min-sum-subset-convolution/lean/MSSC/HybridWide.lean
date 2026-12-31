import MSSC.FlowScalePass

/-! Compare the table length against a fixed polynomial threshold.
The degree determines the length of the unrolled multiplication chain. -/
namespace MSSC.RAM.Flow.Hybrid

private def polynomial : Nat → Cmd
  | 0 => .skip
  | d+1 => .seq (polynomial d) (.op (.mul 5 5 11))

def wideTest (D : Nat) : Cmd :=
  .seq Pack.pointer
  (.seq (.op (.literal 11 128))
  (.seq (.op (.div 10 25 11))
  (.seq (.op (.add 11 0 1))
  (.seq (.op (.literal 12 2))
  (.seq (.op (.add 11 11 12))
  (.seq (polynomial D)
        (.op (.sub 10 10 5))))))))

private theorem fits_nat {d W : Nat} (bits : d+2 ≤ W) : Data W (d : Int) :=
  Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self d) 2) bits

private theorem polynomial_eval {H W p : Nat} {m : Mem} (D : Nat)
    (one : m 5 = 1) (arg : m 11 = p) (pos : 0 < p)
    (reg : Addr H W 11) (bits : p^D+2 ≤ W) :
    ∃ t, Eval H W (polynomial D) m t D ∧ t 5 = ↑(p^D : Nat) ∧
      (∀ j, j ≠ 5 → t j = m j) := by
  induction D with
  | zero => exact ⟨m,.skip _,by simpa using one,fun _ _ => rfl⟩
  | succ d ih =>
    have prev : p^d ≤ p^(d+1) := Nat.pow_le_pow_right pos (Nat.le_succ _)
    obtain ⟨u,run,val,save⟩ := ih (by omega)
    have r₅ : Addr H W 5 := reg.down (by decide)
    have step := Eval.binary .mul (m:=u) r₅ r₅ reg (fits_nat bits)
      (by simp [Bin.apply,val,save 11 (by decide),arg,Nat.pow_succ])
    exact ⟨_,run.seq step,write_same ..,fun j ne => (write_other ne _ _).trans (save j ne)⟩

private theorem fits_diff {n p W : Nat} (left : n+2 ≤ W) (right : p+2 ≤ W) :
    Data W (↑(2^n : Nat) - (p : Int)) := by
  by_cases le : p ≤ 2^n
  · exact Nat.le_trans (Kron.width_of_pow (m:=n) (by omega)) left
  · rw [show ↑(2^n : Nat) - (p : Int) = -↑(p-2^n : Nat) by omega]
    unfold Data
    rw [Int.natAbs_neg,Int.natAbs_natCast]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.log2_le_self _)
      (Nat.sub_le p (2^n))) 2) right

variable {n β H W : Nat} {m : Mem}

theorem wide_eval_zero (D : Nat) (sz : m 0 = (n : Int)) (bb : m 1 = (β : Int))
    (high : 256*2^n ≤ H) (bits : n+β+30+(n+β+2)^D ≤ W) :
    ∃ t l, l ≤ 4*n+D+20 ∧ Eval H W (wideTest D) m t l ∧
      t 10 = ↑(2^n : Nat) - ↑((n+β+2)^D : Nat) ∧ t 3 = 0 ∧
      (∀ j, j < 2 ∨ j = 8 ∨ j = 9 ∨ 64 ≤ j → t j = m j) := by
  have last : Addr H W (Pack.base n+62) := (Pack.base_addr n).mono high (by omega)
  have reg : Addr H W (Pack.base n) := last.down (Nat.le_add_right ..)
  have room := Pack.base_room n
  have pos := Nat.two_pow_pos n
  have minBase : 128 ≤ Pack.base n := by unfold Pack.base; omega
  have r₀ : Addr H W 0 := reg.down (by omega)
  have r₁ : Addr H W 1 := reg.down (by omega)
  have r₂ : Addr H W 2 := reg.down (by omega)
  have r₅ : Addr H W 5 := reg.down (by omega)
  have r₁₀ : Addr H W 10 := reg.down (by omega)
  have r₁₁ : Addr H W 11 := reg.down (by omega)
  have r₁₂ : Addr H W 12 := reg.down (by omega)
  have r₂₅ : Addr H W 25 := reg.down (by omega)
  have count : Addr H W (2^n) := reg.down (by omega)
  obtain ⟨s,ptr,z,one,dst,keep⟩ := Pack.pointer_eval sz reg
  have width : Data W (n+β : Nat) := fits_nat (by omega)
  have base : Data W (n+β+2 : Nat) := fits_nat (by omega)
  have diff : Data W (↑(2^n : Nat) - ↑((n+β+2)^D : Nat)) := fits_diff (by omega) (by omega)
  let s₁ := write s 11 128
  let s₂ := write s₁ 10 (2^n : Nat)
  let s₃ := write s₂ 11 (n+β : Nat)
  let s₄ := write s₃ 12 2
  let s₅ := write s₄ 11 (n+β+2 : Nat)
  have e₁ : Eval H W (.op (.literal 11 128)) s s₁ 1 :=
    .op (.literal r₁₁ (reg.down minBase).data)
  have e₂ := Eval.binary .div (m:=s₁) r₁₀ r₂₅ r₁₁ count.data
    (by simp [Bin.apply,s₁,write,dst,Pack.base])
  have e₃ := Eval.binary .add (m:=s₂) r₁₁ r₀ r₁ width (by
    simp [Bin.apply,s₂,s₁,write,keep 0 (by decide) (by decide) (by decide) (by decide),
      keep 1 (by decide) (by decide) (by decide) (by decide),sz,bb])
  have e₄ : Eval H W (.op (.literal 12 2)) s₃ s₄ 1 := .op (.literal r₁₂ r₂.data)
  have e₅ := Eval.binary .add (m:=s₄) r₁₁ r₁₁ r₁₂ base (by simp [Bin.apply,s₄,s₃,write])
  have frame (j : Nat) (a : j ≠ 10) (b : j ≠ 11) (c : j ≠ 12) : s₅ j = s j := by
    simp [s₅,s₄,s₃,s₂,s₁,write,a,b,c]
  obtain ⟨u,chain,threshold,save⟩ := polynomial_eval (p:=n+β+2) D
    ((frame 5 (by decide) (by decide) (by decide)).trans one) (write_same ..)
    (by omega) r₁₁ (by omega)
  have sub := Eval.binary .sub (m:=u) r₁₀ r₁₀ r₅ diff
    (by simp [Bin.apply,threshold,save 10 (by decide),s₅,s₄,s₃,s₂,write])
  refine ⟨_,_,?_,ptr.seq (e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (chain.seq sub)))))),
    write_same ..,?_,?_⟩
  · omega
  · rw [write_other (show 3 ≠ 10 by decide),save 3 (by decide),
      frame 3 (by decide) (by decide) (by decide),z]
  · intro j hj
    rw [write_other (show j ≠ 10 by omega),save j (by omega),
      frame j (by omega) (by omega) (by omega),keep j (by omega) (by omega) (by omega) (by omega)]

theorem wide_eval (D : Nat) (sz : m 0 = (n : Int)) (bb : m 1 = (β : Int))
    (high : 256*2^n ≤ H) (bits : n+β+30+(n+β+2)^D ≤ W) :
    ∃ t l, l ≤ 4*n+D+20 ∧ Eval H W (wideTest D) m t l ∧
      t 10 = ↑(2^n : Nat) - ↑((n+β+2)^D : Nat) ∧
      (∀ j, j < 2 ∨ j = 8 ∨ j = 9 ∨ 64 ≤ j → t j = m j) := by
  obtain ⟨t,l,cost,run,diff,_,keep⟩ := wide_eval_zero D sz bb high bits
  exact ⟨t,l,cost,run,diff,keep⟩

end MSSC.RAM.Flow.Hybrid
