import MSSC.FlowStep
import MSSC.KronWidth

/-! Unroll a dot product with literal coefficients. Register 10 holds
the input pointer and register 14 accumulates the partial sums. -/
namespace MSSC.RAM.Flow.SliceK

private def accumulate (i : Nat) (c : Int) : Cmd :=
  .seq (.op (.literal 15 i))
  (.seq (.op (.add 15 10 15))
  (.seq (.op (.load 16 15))
  (.seq (.op (.literal 17 c))
  (.seq (.op (.mul 16 16 17))
        (.op (.add 14 14 16))))))

def dot : {p : Nat} → (Fin p → Int) → Cmd
  | 0,_ => .op (.literal 14 0)
  | p+1,f => .seq (dot (p:=p) (fun i => f i.castSucc)) (accumulate p (f (Fin.last p)))

private theorem sigma_last (p : Nat) (g : Fin (p+1) → Int) :
    Kron.sigma (p+1) g = Kron.sigma p (fun i => g i.castSucc) + g (Fin.last p) := by
  have first (d : Nat) (f : Fin (d+1) → Int) :
      Kron.sigma (d+1) f = f 0 + Kron.sigma d (fun i => f i.succ) := by
    rw [Kron.sigma,List.ofFn_succ,List.sum_cons]
    rfl
  induction p with
  | zero => rw [first]; simp [Kron.sigma]
  | succ p ih =>
    rw [first,ih,first p,Int.add_assoc]
    rfl

private theorem accumulate_eval {s i H W : Nat} {m : Mem} {x c : Int}
    (base : m 10 = s) (room : 64 ≤ s) (ptr : Addr H W (s+i))
    (val : m (s+i) = x) (data : Data W x) (coeff : Data W c)
    (prod : Data W (x*c)) (total : Data W (m 14+x*c)) :
    ∃ t, Eval H W (accumulate i c) m t 6 ∧ t 14 = m 14+x*c ∧
      (∀ j, j < 14 ∨ 17 < j → t j = m j) := by
  have r₁₀ : Addr H W 10 := ptr.down (by omega)
  have r₁₄ : Addr H W 14 := ptr.down (by omega)
  have r₁₅ : Addr H W 15 := ptr.down (by omega)
  have r₁₆ : Addr H W 16 := ptr.down (by omega)
  have r₁₇ : Addr H W 17 := ptr.down (by omega)
  let s₁ := write m 15 i
  let s₂ := write s₁ 15 (s+i : Nat)
  let s₃ := write s₂ 16 x
  let s₄ := write s₃ 17 c
  let s₅ := write s₄ 16 (x*c)
  have e₁ : Eval H W (.op (.literal 15 i)) m s₁ 1 :=
    .op (.literal r₁₅ (ptr.down (by omega)).data)
  have e₂ := Eval.binary .add (m:=s₁) r₁₅ r₁₀ r₁₅ ptr.data
    (by simp [Bin.apply,s₁,write,base])
  have e₃ := Eval.load (m:=s₂) r₁₆ r₁₅ ptr data (write_same ..)
    (by simp [s₂,s₁,write,show s+i ≠ 15 by omega,val])
  have e₄ : Eval H W (.op (.literal 17 c)) s₃ s₄ 1 := .op (.literal r₁₇ coeff)
  have e₅ := Eval.binary .mul (m:=s₄) r₁₆ r₁₆ r₁₇ prod (by simp [Bin.apply,s₄,s₃,write])
  have e₆ := Eval.binary .add (m:=s₅) r₁₄ r₁₄ r₁₆ total
    (by simp [Bin.apply,s₅,s₄,s₃,s₂,s₁,write])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),write_same ..,?_⟩
  intro j hj
  simp [s₅,s₄,s₃,s₂,s₁,write,show j ≠ 14 by omega,show j ≠ 15 by omega,
    show j ≠ 16 by omega,show j ≠ 17 by omega]

theorem dot_exact {p s H W k w : Nat} {m : Mem} (f : Fin p → Int)
    (base : m 10 = s) (room : 64 ≤ s) (last : Addr H W (s+p)) (hp : p ≤ 2^k)
    (hc : ∀ a, (f a).natAbs ≤ 2^k)
    (hv : ∀ a : Fin p, (m (s+a.val)).natAbs ≤ 2^w) (bits : 2*k+w+2 ≤ W) :
    ∃ t, Eval H W (dot f) m t (6*p+1) ∧
      t 14 = Kron.sigma p (fun a => m (s+a.val) * f a) ∧
      (∀ j, j < 14 ∨ 17 < j → t j = m j) := by
  induction p with
  | zero =>
    have reg : Addr H W 14 := last.down (by omega)
    exact ⟨write m 14 0,.op (.literal reg (reg.down (j:=0) (by decide)).data),
      by simp [Kron.sigma],fun j hj => write_other (by omega) _ _⟩
  | succ p ih =>
    have ptr : Addr H W (s+p) := last.down (by omega)
    obtain ⟨u,run,acc,keep⟩ := ih (fun i => f i.castSucc) ptr (by omega)
      (fun i => hc i.castSucc) (fun i => hv i.castSucc)
    have term (i : Fin (p+1)) : (m (s+i.val) * f i).natAbs ≤ 2^(w+k) := by
      rw [Int.natAbs_mul,Nat.pow_add]
      exact Nat.mul_le_mul (hv i) (hc i)
    have total : Data W (Kron.sigma (p+1) (fun i => m (s+i.val) * f i)) :=
      Nat.le_trans (Kron.sigma_sublist_width _ _ _ _ hp term (.refl _)) (by omega)
    rw [sigma_last] at total
    have fit : Data W (u 14 + m (s+p) * f (Fin.last p)) := by rw [acc]; exact total
    obtain ⟨t,step,out,save⟩ := accumulate_eval ((keep 10 (by decide)).trans base) room ptr
      (keep (s+p) (by omega)) (Nat.le_trans (Kron.width_of_pow (hv (Fin.last p))) (by omega))
      (Nat.le_trans (Kron.width_of_pow (hc (Fin.last p))) (by omega))
      (Nat.le_trans (Kron.width_of_pow (term (Fin.last p))) (by omega)) fit
    rw [show 6*(p+1)+1 = 6*p+1+6 by omega]
    exact ⟨_,run.seq step,by rw [out,acc,sigma_last p,Fin.val_last]; simp only [Fin.val_castSucc],
      fun j hj => (save j hj).trans (keep j hj)⟩

theorem dot_eval {p s H W k w : Nat} {m : Mem} (f : Fin p → Int)
    (base : m 10 = s) (room : 64 ≤ s) (last : Addr H W (s+p)) (hp : p ≤ 2^k)
    (hc : ∀ a, (f a).natAbs ≤ 2^k)
    (hv : ∀ a : Fin p, (m (s+a.val)).natAbs ≤ 2^w) (bits : 2*k+w+2 ≤ W) :
    ∃ t l, l ≤ 6*p+3 ∧ Eval H W (dot f) m t l ∧
      t 14 = Kron.sigma p (fun a => m (s+a.val) * f a) ∧
      (∀ j, j < 14 ∨ 17 < j → t j = m j) := by
  obtain ⟨t,run,out,save⟩ := dot_exact f base room last hp hc hv bits
  exact ⟨t,_,by omega,run,out,save⟩

end MSSC.RAM.Flow.SliceK
