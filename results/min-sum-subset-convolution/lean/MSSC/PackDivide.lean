import MSSC.FoldPad

/-! In-place division of a bounded output tape by one integer.
The width proof allows negative numerators and unused positions. -/
namespace MSSC.RAM.Flow.NormalizeK
variable {y N H W : Nat} {D : Int} {m : Mem}

private theorem data_div {a : Int} (h : Data W a) (d : Int) : Data W (a/d) := by
  have g : (a/d).natAbs ≤ a.natAbs := Int.natAbs_ediv_le_natAbs ..
  by_cases z : (a/d).natAbs = 0
  · unfold Data at *
    rw [z]
    have := Nat.log2_le_self 0
    omega
  have e := (Nat.le_log2 (n:=a.natAbs) (by omega)).mpr (Nat.le_trans (Nat.log2_self_le z) g)
  exact Nat.le_trans (Nat.add_le_add_right e 2) h

def divide : Cmd :=
  .loop 11 2 (.seq (.op (.load 13 10))
    (.seq (.op (.div 13 13 12)) (.seq (.op (.store 10 13))
      (.seq (.op (.add 10 10 3)) (.op (.sub 11 11 3))))))

theorem divide_eval (z : m 2 = 0) (o : m 3 = 1) (base : m 10 = y)
    (size : m 11 = N) (denom : m 12 = D)
    (lo : 64 ≤ y) (end1 : Addr H W (y+N))
    (bound : ∀ i, i < N → Data W (m (y+i))) :
    ∃ t, Eval H W divide m t (7*N+1) ∧ (∀ i, i < N → t (y+i) = m (y+i)/D) ∧
      (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 13 → j < y ∨ y+N ≤ j → t j = m j) := by
  induction N generalizing y m with
  | zero =>
    exact ⟨m, .done (end1.down (by omega)) (by omega), fun _ h => by omega, fun _ _ _ _ _ => rfl⟩
  | succ N ih =>
    have reg (j : Nat) (h : j ≤ 13) : Addr H W j := end1.down (by omega)
    have r₂ := reg 2 (by decide)
    have r₃ := reg 3 (by decide)
    have r₁₀ := reg 10 (by decide)
    have r₁₁ := reg 11 (by decide)
    have r₁₂ := reg 12 (by decide)
    have r₁₃ := reg 13 (by decide)
    have dst : Addr H W y := end1.down (by omega)
    have next : Addr H W (y+1) := end1.down (by omega)
    have cnt : Addr H W N := end1.down (by omega)
    let u := write m 13 (m y)
    let v := write u 13 (m y/D)
    let a := write v y (m y/D)
    let b := write a 10 (y+1 : Nat)
    let c := write b 11 N
    have init : Data W (m y) := bound 0 (by omega)
    have res := data_div init D
    have load := Eval.load r₁₃ r₁₀ dst init base rfl
    have div := Eval.binary .div (m:=u) r₁₃ r₁₃ r₁₂ res (by simp [Bin.apply,u,write,denom])
    have save := Eval.store (m:=v) r₁₀ r₁₃ dst res (by simp [v,u,write,base]) (write_same ..)
    have step₁ := Eval.binary .add (m:=a) r₁₀ r₁₀ r₃ next.data (by
      simp [Bin.apply,a,v,u,write,show 10 ≠ y by omega,show 3 ≠ y by omega,base,o])
    have step₂ := Eval.binary .sub (m:=b) r₁₁ r₁₁ r₃ cnt.data (by
      simp [Bin.apply,b,a,v,u,write,show 11 ≠ y by omega,show 3 ≠ y by omega,size,o])
    have keep (j : Nat) (h₁ : j ≠ 10) (h₂ : j ≠ 11) (h₃ : j ≠ 13) (h₄ : j ≠ y) :
        c j = m j := by simp [c,b,a,v,u,write,h₁,h₂,h₃,h₄]
    have shifted (i : Nat) : c (y+1+i) = m (y+(i+1)) := by
      rw [keep _ (by omega) (by omega) (by omega) (by omega),show y+1+i=y+(i+1) by omega]
    have cz := (keep 2 (by decide) (by decide) (by decide) (by omega)).trans z
    have co := (keep 3 (by decide) (by decide) (by decide) (by omega)).trans o
    have cd := (keep 12 (by decide) (by decide) (by decide) (by omega)).trans denom
    obtain ⟨t,rest,fill,same⟩ := ih (y:=y+1) cz co (by simp [c,b,write])
      (write_same ..) cd (by omega) (end1.down (by omega)) (by
        intro i hi; rw [shifted]; exact bound _ (by omega))
    rw [show 7*(N+1)+1 = 1+(1+(1+(1+(1+1))))+1+(7*N+1) by omega]
    refine ⟨t, .again r₁₁ (by omega) (load.seq (div.seq (save.seq (step₁.seq step₂)))) r₂
      (Int.le_of_eq cz) rest,?_,?_⟩
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero,same y (by omega) (by omega) (by omega) (by omega)]
        simp [c,b,a,write,show y ≠ 11 by omega,show y ≠ 10 by omega]
      | succ i =>
        rw [show y+(i+1) = y+1+i by omega,fill _ (by omega),shifted,show y+1+i=y+(i+1) by omega]
    · intro j h₁ h₂ h₃ away
      exact (same j h₁ h₂ h₃ (by omega)).trans (keep j h₁ h₂ h₃ (by omega))

end MSSC.RAM.Flow.NormalizeK
