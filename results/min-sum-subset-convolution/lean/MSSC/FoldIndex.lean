import MSSC.FoldIndexLoop

/-! A fixed RAM program for the cyclic scatter key. It evaluates the
word at radix r and takes its remainder modulo Q. The number of steps
depends only on the digit count, including when the word is empty. -/
namespace MSSC.RAM.Flow.FoldK

def keyFinish : Cmd :=
  .seq (.op (.div 41 33 32))
  (.seq (.op (.mul 42 32 41))
        (.op (.sub 33 33 42)))

def keyCmd (r : Nat) : Cmd := .seq (keyInit r) (.seq keyLoop keyFinish)

theorem keyFinish_eval {x Q H W B : Nat} {m : Mem}
    (pos : 0 < Q) (num : m 33 = x) (modulus : m 32 = Q)
    (reg : Addr H W 45) (fit : ∀ x : Nat, x ≤ B → Data W (x : Int))
    (le : x ≤ B) (modfit : Q ≤ B) :
    ∃ t, Eval H W keyFinish m t 3 ∧ t 33 = ↑(x%Q : Nat) ∧
      (∀ j, j < 33 ∨ 45 < j → t j = m j) := by
  have a₃₂ : Addr H W 32 := reg.down (by decide)
  have a₃₃ : Addr H W 33 := reg.down (by decide)
  have a₄₁ : Addr H W 41 := reg.down (by decide)
  have a₄₂ : Addr H W 42 := reg.down (by decide)
  have ident := Nat.div_add_mod x Q
  let s₁ := write m 41 ((x/Q : Nat) : Int)
  let s₂ := write s₁ 42 ((Q*(x/Q) : Nat) : Int)
  have e₁ := Eval.binary .div (m:=m) a₄₁ a₃₃ a₃₂
    (fit (x/Q) (Nat.le_trans (Nat.div_le_self ..) le))
    (by simp only [Bin.apply,num,modulus,Int.natCast_ediv])
  have e₂ := Eval.binary .mul (m:=s₁) a₄₂ a₃₂ a₄₁
    (fit (Q*(x/Q)) (by omega)) (by simp [Bin.apply,s₁,write,modulus])
  have e₃ := Eval.binary .sub (m:=s₂) a₃₃ a₃₃ a₄₂
    (fit (x%Q) (Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ pos)) modfit)) (by
      have eq := congrArg (fun u : Nat => (u : Int)) ident
      simp at eq
      simp [Bin.apply,s₂,s₁,write,num]
      omega)
  refine ⟨_,e₁.seq (e₂.seq e₃),write_same ..,?_⟩
  intro j hj
  simp [s₂,s₁,write,show j ≠ 41 by omega,show j ≠ 42 by omega,show j ≠ 33 by omega]

variable {r d Q H W k : Nat} {m : Mem}

theorem key_exact (z : Kron.Word (Cyclic.size r) d) (pos : 0 < Q) (radix : 0 < r)
    (index : m 30 = ↑(Kron.index z).val) (digits : m 31 = d) (modulus : m 32 = Q)
    (reg : Addr H W 45) (dim : Cyclic.size r ≤ 2^k) (fits : Q ≤ 2^k)
    (bits : 4*k*(d+1)+d+20 ≤ W) :
    ∃ t, Eval H W (keyCmd r) m t (10*d+12) ∧ t 33 = ↑(Cyclic.value r z % Q : Nat) ∧
      (∀ j, j < 33 ∨ 45 < j → t j = m j) := by
  let b := k*(d+1)+d+1
  let B := 2^b
  have fit (x : Nat) (hx : x ≤ B) : Data W (x : Int) := by
    have h : (x : Int).natAbs ≤ 2^b := by rw [Int.natAbs_natCast]; exact hx
    apply Nat.le_trans (Kron.width_of_pow h)
    unfold b
    rw [Nat.mul_assoc 4] at bits
    omega
  have exp : k + k*d + d + 1 = b := by unfold b; rw [Nat.mul_succ]; omega
  have dims : 2^k ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
  have cnt : d ≤ B := Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=d)))
    (Nat.pow_le_pow_right (by decide) (by omega))
  have p : (Cyclic.size r)^d ≤ 2^(k*d) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left dim d
  have idx : (Kron.index z).val ≤ B := Nat.le_trans (Nat.le_of_lt (Kron.index z).isLt)
    (Nat.le_trans p (Nat.pow_le_pow_right (by decide) (by omega)))
  have bound : r^d ≤ 2^(k*d) := Nat.le_trans (Nat.pow_le_pow_left (Cyclic.size_ge r) d) p
  have out : Cyclic.value r z ≤ B := by
    have h := Cyclic.value_bound radix z
    have big : 2*2^(k*d) ≤ B := by
      rw [← Nat.pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have pow : r^d ≤ B := Nat.le_trans bound (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨s,init,h,same⟩ := keyInit_eval index digits reg fit (Nat.le_trans dim dims) idx cnt
  obtain ⟨u,loop,val,save⟩ := keyLoop_eval z h radix reg fit idx cnt
    (by simpa using out) (by simpa using pow)
  simp only [Nat.one_mul,Nat.zero_add] at val
  have uq : u 32 = (Q:Int) := (save 32 (by omega)).trans ((same 32 (by omega)).trans modulus)
  obtain ⟨t,fin,ans,rest⟩ := keyFinish_eval pos val uq reg fit out (Nat.le_trans fits dims)
  rw [show 10*d+12 = 8+(10*d+1+3) by omega]
  refine ⟨_,init.seq (loop.seq fin),ans,?_⟩
  intro j hj
  rw [rest j hj,save j hj,same j hj]

theorem key_eval (z : Kron.Word (Cyclic.size r) d) (pos : 0 < Q) (radix : 0 < r)
    (index : m 30 = ↑(Kron.index z).val) (digits : m 31 = d) (modulus : m 32 = Q)
    (reg : Addr H W 45) (dim : Cyclic.size r ≤ 2^k) (fits : Q ≤ 2^k)
    (bits : 4*k*(d+1)+d+20 ≤ W) :
    ∃ t l, l ≤ 20*d+15 ∧ Eval H W (keyCmd r) m t l ∧
      t 33 = ↑(Cyclic.value r z % Q : Nat) ∧ (∀ j, j < 33 ∨ 45 < j → t j = m j) := by
  obtain ⟨t,ev,ans,frame⟩ := key_exact z pos radix index digits modulus reg dim fits bits
  exact ⟨t,_,by omega,ev,ans,frame⟩

end MSSC.RAM.Flow.FoldK
