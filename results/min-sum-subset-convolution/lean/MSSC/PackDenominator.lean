import MSSC.PackDivide

/-! Recover the exact Walsh denominator using the block count in
register 29. The number of operations is linear in that count. -/
namespace MSSC.RAM.Flow.NormalizeK
variable {H W n d e : Nat} {m : Mem}

def repeatScale : Cmd :=
  .loop 29 2 (.seq (.op (.mul 12 12 13)) (.op (.sub 29 29 3)))

def denominator (d : Nat) : Cmd :=
  .seq (.op (.literal 13 ((2:Int)^d))) (.seq (.op (.literal 12 1)) repeatScale)

private theorem fit_power {e : Nat} (bits : e+2 ≤ W) : Data W ((2:Int)^e) := by
  have le : ((2:Int)^e).natAbs ≤ 2^e := by rw [Int.natAbs_pow]; exact Nat.le_refl _
  exact Nat.le_trans (Kron.width_of_pow le) bits

private theorem repeat_eval (z : m 2 = 0) (o : m 3 = 1) (size : m 29 = n)
    (input : m 13 = (2:Int)^d) (init : m 12 = (2:Int)^e)
    (reg : Addr H W 29) (bits : e+d*n+n+2 ≤ W) :
    ∃ t, Eval H W repeatScale m t (4*n+1) ∧ t 12 = (2:Int)^(e+d*n) ∧
      ∀ j, j ≠ 12 → j ≠ 29 → t j = m j := by
  induction n generalizing e m with
  | zero =>
    exact ⟨m,.done reg (by omega),by simpa using init,fun _ _ _ => rfl⟩
  | succ n ih =>
    have r₂ : Addr H W 2 := reg.down (by decide)
    have r₃ : Addr H W 3 := reg.down (by decide)
    have r₁₂ : Addr H W 12 := reg.down (by decide)
    have r₁₃ : Addr H W 13 := reg.down (by decide)
    rw [Nat.mul_succ] at bits
    let u := write m 12 ((2:Int)^(e+d))
    let v := write u 29 (n : Int)
    have a := Eval.binary .mul (m:=m) r₁₂ r₁₂ r₁₃ (fit_power (e:=e+d) (by omega))
      (by rw [Bin.apply,init,input,Int.pow_add])
    have width : Data W (n : Int) := Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self n) 2) (by omega)
    have b := Eval.binary .sub (m:=u) reg reg r₃ width (by simp [Bin.apply,u,write,size,o])
    have vz : v 2 = 0 := by simp [v,u,write,z]
    obtain ⟨t,run,out,keep⟩ := ih (m:=v) (e:=e+d) vz (by simp [v,u,write,o]) (write_same ..)
      (by simp [v,u,write,input]) (by simp [v,u,write]) (by omega)
    rw [show 4*(n+1)+1 = 1+(1+1)+1+(4*n+1) by omega]
    refine ⟨t,.again reg (by omega) (a.seq b) r₂ (Int.le_of_eq vz) run,?_,?_⟩
    · rw [out,Nat.mul_succ,show e+d+d*n=e+(d*n+d) by omega]
    · intro j h₁ h₂
      rw [keep j h₁ h₂]
      simp [v,u,write,h₁,h₂]

theorem denominator_eval (z : m 2 = 0) (o : m 3 = 1) (size : m 29 = n)
    (reg : Addr H W 29) (pos : 0 < n) (bits : d*n+n+2 ≤ W) :
    ∃ t, Eval H W (denominator d) m t (4*n+3) ∧ t 12 = (2:Int)^(d*n) ∧
      ∀ j, j ≠ 12 → j ≠ 13 → j ≠ 29 → t j = m j := by
  let u := write m 13 ((2:Int)^d)
  let v := write u 12 1
  have hd := Nat.le_mul_of_pos_right d pos
  have a : Eval H W (.op (.literal 13 ((2:Int)^d))) m u 1 :=
    .op (.literal (reg.down (by decide)) (fit_power (by omega)))
  have b : Eval H W (.op (.literal 12 1)) u v 1 :=
    .op (.literal (reg.down (by decide)) (reg.down (j:=1) (by decide)).data)
  obtain ⟨t,run,out,keep⟩ := repeat_eval (m:=v) (n:=n) (d:=d) (e:=0) (by simp [v,u,write,z])
    (by simp [v,u,write,o]) (by simp [v,u,write,size]) (by simp [v,u,write])
    (by simp [v,u]) reg (by omega)
  rw [show 4*n+3 = 1+(1+(4*n+1)) by omega]
  refine ⟨t,a.seq (b.seq run),by simpa using out,?_⟩
  intro j h₁ h₂ h₃
  rw [keep j h₁ h₃]
  simp [v,u,write,h₁,h₂]

end MSSC.RAM.Flow.NormalizeK
