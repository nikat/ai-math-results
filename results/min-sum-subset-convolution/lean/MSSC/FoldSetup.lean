import MSSC.FoldSetupLog

/-! Initialize both array lengths from the digit count. Each iteration
of the second loop multiplies the two running powers by their bases. -/
namespace MSSC.RAM.Flow.FoldK

private def pairStep : Cmd :=
  .seq (.op (.mul 47 47 10))
  (.seq (.op (.mul 48 48 11))
        (.op (.sub 12 12 3)))

private def pairCmd (r R : Nat) : Cmd :=
  .seq (.op (.literal 10 r))
  (.seq (.op (.literal 11 R))
  (.seq (.op (.add 12 29 2))
  (.seq (.op (.literal 47 1))
  (.seq (.op (.literal 48 1))
        (.loop 12 2 pairStep)))))

def setup (a : Nat) : Cmd :=
  .seq (depthCmd a) (pairCmd (2^a) (Cyclic.size (2^a)))

variable {d i j r R k H W : Nat} {m : Mem}

private theorem pairLoop_eval (zero : m 2 = 0) (one : m 3 = 1)
    (base : m 10 = r) (size : m 11 = R) (cnt : m 12 = j)
    (left : m 47 = ↑(r^i : Nat)) (right : m 48 = ↑(R^i : Nat)) (eq : i+j = d)
    (reg : Addr H W 48) (bits : d+2 ≤ W)
    (fitL : ∀ e, e ≤ d → Data W (r^e : Nat)) (fitR : ∀ e, e ≤ d → Data W (R^e : Nat)) :
    ∃ t, Eval H W (.loop 12 2 pairStep) m t (5*j+1) ∧
      t 47 = ↑(r^d : Nat) ∧ t 48 = ↑(R^d : Nat) ∧
      (∀ a, a ≠ 12 → a ≠ 47 → a ≠ 48 → t a = m a) := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₃ : Addr H W 3 := reg.down (by decide)
  have r₁₀ : Addr H W 10 := reg.down (by decide)
  have r₁₁ : Addr H W 11 := reg.down (by decide)
  have r₁₂ : Addr H W 12 := reg.down (by decide)
  have r₄₇ : Addr H W 47 := reg.down (by decide)
  induction j generalizing i m with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    exact ⟨m,.done r₁₂ (by omega),left,right,fun _ _ _ _ => rfl⟩
  | succ j ih =>
    let u := write m 47 (r^(i+1) : Nat)
    let v := write u 48 (R^(i+1) : Nat)
    let s := write v 12 j
    have small : Data W (j : Int) :=
      Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self j) 2) (by omega)
    have mulL := Eval.binary .mul (m:=m) r₄₇ r₄₇ r₁₀ (fitL (i+1) (by omega))
      (by simp [Bin.apply,left,base,Nat.pow_succ])
    have mulR := Eval.binary .mul (m:=u) reg reg r₁₁ (fitR (i+1) (by omega))
      (by simp [Bin.apply,u,write,right,size,Nat.pow_succ])
    have sub := Eval.binary .sub (m:=v) r₁₂ r₁₂ r₃ small
      (by simp [Bin.apply,v,u,write,cnt,one])
    have sz : s 2 = 0 := by simp [s,v,u,write,zero]
    obtain ⟨t,loop,outL,outR,save⟩ := ih (i:=i+1) sz (by simp [s,v,u,write,one])
      (by simp [s,v,u,write,base]) (by simp [s,v,u,write,size]) (write_same ..)
      (by simp [s,v,u,write]) (by simp [s,v,write]) (by omega)
    rw [show 5*(j+1)+1 = 1+3+1+(5*j+1) by omega]
    refine ⟨_,.again r₁₂ (by omega) (mulL.seq (mulR.seq sub)) r₂ (Int.le_of_eq sz) loop,
      outL,outR,?_⟩
    intro a b c e
    rw [save a b c e]
    simp [s,v,u,write,b,c,e]

private theorem pair_eval (zero : m 2 = 0) (one : m 3 = 1) (arg : m 29 = d)
    (radix : r ≤ 2^k) (size : R ≤ 2^k) (depth : d ≤ k+1)
    (reg : Addr H W 48) (bits : 10*(k+1)*(k+1)+100 ≤ W) :
    ∃ t, Eval H W (pairCmd r R) m t (5*d+6) ∧
      t 47 = ↑(r^d : Nat) ∧ t 48 = ↑(R^d : Nat) ∧
      (∀ a, (a < 10 ∨ 12 < a) → a ≠ 47 → a ≠ 48 → t a = m a) := by
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₁₀ : Addr H W 10 := reg.down (by decide)
  have r₁₁ : Addr H W 11 := reg.down (by decide)
  have r₁₂ : Addr H W 12 := reg.down (by decide)
  have r₂₉ : Addr H W 29 := reg.down (by decide)
  have r₄₇ : Addr H W 47 := reg.down (by decide)
  have room := Nat.le_mul_of_pos_right (10*(k+1)) (show 0 < k+1 by omega)
  have extra := Nat.mul_le_mul_right (k+1) (show k ≤ 10*(k+1) by omega)
  have fit (p : Nat) (hp : p ≤ 2^k) (e : Nat) (he : e ≤ d) : Data W (p^e : Nat) := by
    have value : p^e ≤ 2^(k*e) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hp e
    have := Nat.mul_le_mul_left k (show e ≤ k+1 by omega)
    exact setup_data value (by omega)
  have dd : Data W (d : Int) :=
    Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self d) 2) (by omega)
  have d₁ := (reg.down (j:=1) (by decide)).data
  let s₁ := write m 10 r
  let s₂ := write s₁ 11 R
  let s₃ := write s₂ 12 d
  let s₄ := write s₃ 47 1
  let s₅ := write s₄ 48 1
  have e₁ : Eval H W (.op (.literal 10 r)) m s₁ 1 := .op (.literal r₁₀ (setup_data radix (by omega)))
  have e₂ : Eval H W (.op (.literal 11 R)) s₁ s₂ 1 := .op (.literal r₁₁ (setup_data size (by omega)))
  have e₃ := Eval.binary .add (m:=s₂) r₁₂ r₂₉ r₂ dd (by simp [Bin.apply,s₂,s₁,write,arg,zero])
  have e₄ : Eval H W (.op (.literal 47 1)) s₃ s₄ 1 := .op (.literal r₄₇ d₁)
  have e₅ : Eval H W (.op (.literal 48 1)) s₄ s₅ 1 := .op (.literal reg d₁)
  have hold (a : Nat) (b : a < 10 ∨ 12 < a) (c : a ≠ 47) (e : a ≠ 48) : s₅ a = m a := by
    simp [s₅,s₄,s₃,s₂,s₁,write,c,e,show a ≠ 10 by omega,show a ≠ 11 by omega,
      show a ≠ 12 by omega]
  obtain ⟨t,loop,outL,outR,keep⟩ := pairLoop_eval (i:=0) (j:=d)
    ((hold 2 (by decide) (by decide) (by decide)).trans zero)
    ((hold 3 (by decide) (by decide) (by decide)).trans one)
    (by simp [s₅,s₄,s₃,s₂,s₁,write]) (by simp [s₅,s₄,s₃,s₂,write])
    (by simp [s₅,s₄,s₃,write]) (by simp [s₅,s₄,write]) (by simp [s₅])
    (Nat.zero_add d) reg (by omega) (fit r radix) (fit R size)
  rw [show 5*d+6 = 1+(1+(1+(1+(1+(5*d+1))))) by omega]
  exact ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq loop)))),outL,outR,
    fun a b c e => (keep a (by omega) c e).trans (hold a b c e)⟩

theorem setup_eval {a Q : Nat} (ha : 0 < a) (pos : 0 < Q) (modulus : m 46 = Q)
    (fits : Q ≤ 2^k) (dim : Cyclic.size (2^a) ≤ 2^k)
    (reg : Addr H W 48) (bits : 10*(k+1)*(k+1)+100 ≤ W) :
    ∃ t l, l ≤ 20*k+50 ∧ Eval H W (setup a) m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 29 = ↑(Cyclic.depth a Q) ∧ t 47 = ↑((2^a)^Cyclic.depth a Q : Nat) ∧
      t 48 = ↑((Cyclic.size (2^a))^Cyclic.depth a Q : Nat) ∧
      (∀ j, j < 2 ∨ (4 ≤ j ∧ j < 10) ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 30 ∨
        j = 46 ∨ 49 ≤ j → t j = m j) := by
  have radix := Nat.le_trans (Cyclic.size_ge _) dim
  have room := Nat.le_mul_of_pos_right (10*(k+1)) (show 0 < k+1 by omega)
  have len : Q.log2 ≤ k :=
    Nat.le_of_lt_succ ((Nat.log2_lt (Nat.ne_of_gt pos)).mpr (by rw [Nat.pow_succ]; omega))
  have depth : Cyclic.depth a Q ≤ k+1 :=
    Nat.succ_le_succ (Nat.div_le_of_le_mul (Nat.le_trans len (Nat.le_mul_of_pos_left _ ha)))
  obtain ⟨u,log,z,o,digits,frame⟩ := depth_eval modulus pos fits radix reg (by omega)
  obtain ⟨t,pow,left,right,save⟩ := pair_eval z o digits radix dim depth reg bits
  refine ⟨_,_,?_,log.seq pow,(save 2 (by decide) (by decide) (by decide)).trans z,
    (save 3 (by decide) (by decide) (by decide)).trans o,
    (save 29 (by decide) (by decide) (by decide)).trans digits,left,right,?_⟩
  · omega
  · intro j hj
    exact (save j (by omega) (by omega) (by omega)).trans
      (frame j (by omega) (by omega) (by omega) (by omega))

end MSSC.RAM.Flow.FoldK
