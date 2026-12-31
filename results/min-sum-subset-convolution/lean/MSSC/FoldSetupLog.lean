import MSSC.CyclicCost
import MSSC.FlowStep

/-! Compute the digit count from the modulus alone. Register 12 starts
at -1, so the final division by two leaves exactly the floor logarithm. -/
namespace MSSC.RAM.Flow.FoldK

variable {Q a k H W : Nat} {m : Mem}

theorem setup_data {N : Nat} (h : N ≤ 2^k) (bits : k+2 ≤ W) : Data W (N : Int) :=
  Nat.le_trans (Kron.width_of_pow (m:=k) (by simpa using h)) bits

private theorem fit_small {N : Nat} (bits : N+2 ≤ W) : Data W (N : Int) :=
  Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self N) 2) bits

private def lengthBits (N : Nat) := if N = 0 then 0 else N.log2+1

private theorem length_step (pos : 0 < Q) : lengthBits Q = lengthBits (Q/2)+1 := by
  by_cases big : 2 ≤ Q
  · rw [lengthBits,ite_eq_right (by omega),Nat.log2_def Q,ite_eq_left big,
      lengthBits,ite_eq_right (by omega)]
  · rw [show Q = 1 by omega]
    decide

private def shrink : Cmd :=
  .seq (.op (.div 11 11 10)) (.op (.add 12 12 3))

def depthCmd (a : Nat) : Cmd :=
  .seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.literal 10 2))
  (.seq (.op (.add 11 46 2))
  (.seq (.op (.literal 12 (-1)))
  (.seq (.loop 11 2 shrink)
  (.seq (.op (.literal 13 a))
  (.seq (.op (.div 29 12 13))
        (.op (.add 29 29 3)))))))))

private theorem shrink_eval {i : Nat}
    (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (num : m 11 = Q) (acc : m 12 = (i:Int)-1)
    (reg : Addr H W 48) (bits : i+lengthBits Q+2 ≤ W) :
    ∃ t, Eval H W (.loop 11 2 shrink) m t (4*lengthBits Q+1) ∧
      t 12 = ↑(i+lengthBits Q : Nat)-1 ∧ (∀ j, j ≠ 11 → j ≠ 12 → t j = m j) := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₃ : Addr H W 3 := reg.down (by decide)
  have r₁₀ : Addr H W 10 := reg.down (by decide)
  have r₁₁ : Addr H W 11 := reg.down (by decide)
  have r₁₂ : Addr H W 12 := reg.down (by decide)
  induction Q using Nat.strongRecOn generalizing i m with
  | ind Q ih =>
    by_cases z : Q = 0
    · subst Q
      exact ⟨m,.done r₁₁ (by omega),acc,fun _ _ _ => rfl⟩
    have step := length_step (Nat.pos_of_ne_zero z)
    have small : Q/2 ≤ 2^(lengthBits Q) := by
      have cap : Q < 2^(lengthBits Q) := by
        rw [lengthBits,ite_eq_right z]
        exact Nat.lt_log2_self
      omega
    let s := write m 11 (Q/2 : Nat)
    let v := write s 12 i
    have div := Eval.binary .div (m:=m) r₁₁ r₁₁ r₁₀ (setup_data small (by omega))
      (by rw [Bin.apply,num,two,Int.natCast_ediv]; rfl)
    have inc := Eval.binary .add (m:=s) r₁₂ r₁₂ r₃ (fit_small (N:=i) (by omega))
      (by simp [Bin.apply,s,write,acc,one])
    have vz : v 2 = 0 := by simp [v,s,write,zero]
    obtain ⟨t,loop,out,save⟩ := ih (Q/2) (by omega) (i:=i+1) vz
      (by simp [v,s,write,one]) (by simp [v,s,write,two]) (by simp [v,s,write])
      (by simp [v]) (by omega)
    refine ⟨t,?_,?_,?_⟩
    · rw [show 4*lengthBits Q+1 = 1+2+1+(4*lengthBits (Q/2)+1) by omega]
      exact .again r₁₁ (by omega) (div.seq inc) r₂ (Int.le_of_eq vz) loop
    · rw [out,show i+1+lengthBits (Q/2) = i+lengthBits Q by omega]
    · intro j a b
      rw [save j a b]
      simp [v,s,write,a,b]

theorem depth_eval (modulus : m 46 = Q) (pos : 0 < Q)
    (fits : Q ≤ 2^k) (radix : 2^a ≤ 2^k) (reg : Addr H W 48) (bits : k+3 ≤ W) :
    ∃ t, Eval H W (depthCmd a) m t (4*Q.log2+13) ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 29 = ↑(Cyclic.depth a Q) ∧
      (∀ j, j ≠ 2 → j ≠ 3 → (j < 10 ∨ 13 < j) → j ≠ 29 → t j = m j) := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₃ : Addr H W 3 := reg.down (by decide)
  have r₁₀ : Addr H W 10 := reg.down (by decide)
  have r₁₁ : Addr H W 11 := reg.down (by decide)
  have r₁₂ : Addr H W 12 := reg.down (by decide)
  have r₁₃ : Addr H W 13 := reg.down (by decide)
  have r₂₉ : Addr H W 29 := reg.down (by decide)
  have r₄₆ : Addr H W 46 := reg.down (by decide)
  have count : lengthBits Q = Q.log2+1 := ite_eq_right (Nat.ne_of_gt pos)
  have size : Q.log2 ≤ k :=
    Nat.le_of_lt_succ ((Nat.log2_lt (Nat.ne_of_gt pos)).mpr (by rw [Nat.pow_succ]; omega))
  have width : a ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp radix
  have small := Nat.div_le_self Q.log2 a
  have d₁ : Data W 1 := (reg.down (j:=1) (by decide)).data
  have neg : Data W (-1) := by unfold Data; rw [Int.natAbs_neg]; exact d₁
  let s₁ := write m 2 0
  let s₂ := write s₁ 3 1
  let s₃ := write s₂ 10 2
  let s₄ := write s₃ 11 Q
  let s₅ := write s₄ 12 (-1)
  have e₁ : Eval H W (.op (.literal 2 0)) m s₁ 1 :=
    .op (.literal r₂ (reg.down (j:=0) (by decide)).data)
  have e₂ : Eval H W (.op (.literal 3 1)) s₁ s₂ 1 := .op (.literal r₃ d₁)
  have e₃ : Eval H W (.op (.literal 10 2)) s₂ s₃ 1 := .op (.literal r₁₀ r₂.data)
  have e₄ := Eval.binary .add (m:=s₃) r₁₁ r₄₆ r₂ (setup_data fits (by omega))
    (by simp [Bin.apply,s₃,s₂,s₁,write,modulus])
  have e₅ : Eval H W (.op (.literal 12 (-1))) s₄ s₅ 1 := .op (.literal r₁₂ neg)
  have z : s₅ 2 = 0 := by simp [s₅,s₄,s₃,s₂,s₁,write]
  have o : s₅ 3 = 1 := by simp [s₅,s₄,s₃,s₂,write]
  obtain ⟨u,loop,out,keep⟩ := shrink_eval (i:=0) (Q:=Q) z o
    (by simp [s₅,s₄,s₃,write]) (by simp [s₅,s₄,write]) (by simp [s₅]) reg (by omega)
  have len : u 12 = ↑Q.log2 := by simpa [count] using out
  let v := write u 13 a
  let t := write v 29 (Q.log2/a : Nat)
  have set : Eval H W (.op (.literal 13 a)) u v 1 := .op (.literal r₁₃ (fit_small (by omega)))
  have div := Eval.binary .div (m:=v) r₂₉ r₁₂ r₁₃
    (fit_small (N:=Q.log2/a) (by omega))
    (by rw [Bin.apply,Int.natCast_ediv]; simp [v,write,len])
  have inc := Eval.binary .add (m:=t) r₂₉ r₂₉ r₃
    (fit_small (N:=Cyclic.depth a Q) (by unfold Cyclic.depth; omega))
    (by simp [Bin.apply,t,v,write,Cyclic.depth,keep 3 (by decide) (by decide),o])
  have frame (j : Nat) (hj : j < 10 ∨ 13 < j) (ne : j ≠ 29) :
      write t 29 (Cyclic.depth a Q) j = s₅ j := by
    simp [t,v,write,ne,show j ≠ 13 by omega,keep j (by omega) (by omega)]
  rw [show 4*Q.log2+13 =
    1+(1+(1+(1+(1+((4*lengthBits Q+1)+(1+(1+1))))))) by omega]
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (loop.seq (set.seq (div.seq inc))))))),
    (frame 2 (by decide) (by decide)).trans z,(frame 3 (by decide) (by decide)).trans o,
    write_same ..,?_⟩
  intro j a b h ne
  rw [frame j h ne]
  simp [s₅,s₄,s₃,s₂,s₁,write,a,b,show j ≠ 10 by omega,show j ≠ 11 by omega,show j ≠ 12 by omega]

end MSSC.RAM.Flow.FoldK
