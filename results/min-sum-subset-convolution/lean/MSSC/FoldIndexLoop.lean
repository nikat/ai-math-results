import MSSC.FoldIndexStep

/-! The stored sum plus the remaining base-r value times the place
weight is constant across the loop. Both terms are nonnegative,
so the same bound suffices for every partial sum. -/
namespace MSSC.RAM.Flow.FoldK

variable {r d H W B : Nat} {m : Mem}

def keyLoop : Cmd := .loop 36 39 keyStep

theorem keyLoop_eval {acc place : Nat} (z : Kron.Word (Cyclic.size r) d)
    (h : KeyRegs m r (Kron.index z).val d acc place)
    (radix : 0 < r) (reg : Addr H W 45) (fit : ∀ x : Nat, x ≤ B → Data W (x : Int))
    (idx : (Kron.index z).val ≤ B) (cnt : d ≤ B)
    (out : acc+place*Cyclic.value r z ≤ B) (pow : place*r^d ≤ B) :
    ∃ t, Eval H W keyLoop m t (10*d+1) ∧ t 33 = ↑(acc+place*Cyclic.value r z : Nat) ∧
      (∀ j, j < 33 ∨ 45 < j → t j = m j) := by
  have guard : Addr H W 36 := reg.down (by decide)
  induction d generalizing acc place m with
  | zero =>
    exact ⟨m,.done guard (by rw [h.count]; decide),by simp [Cyclic.value,h.sum],fun _ _ => rfl⟩
  | succ d ih =>
    let u : Kron.Word (Cyclic.size r) d := fun i => z i.castSucc
    let a := z (Fin.last d)
    have ie : (Kron.index z).val = Cyclic.size r * (Kron.index u).val + a.val := rfl
    have ve : acc + place*Cyclic.value r z =
        (acc + place*a.val) + place*r*Cyclic.value r u := by
      change acc + place*(r*Cyclic.value r u+a.val) = _
      rw [Nat.mul_add,← Nat.mul_assoc]
      omega
    rw [ie] at h idx
    rw [ve] at out
    rw [Nat.pow_succ',← Nat.mul_assoc] at pow
    have nextplace : place*r ≤ B :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos radix)) pow
    obtain ⟨s,ev,next,keep⟩ := keyStep_eval h a.isLt reg fit idx (by omega) (by omega) nextplace
    have le := Nat.le_mul_of_pos_left (Kron.index u).val
      (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)
    obtain ⟨t,rest,answer,same⟩ := ih u next (by omega) (by omega) out pow
    refine ⟨_,?_,by rw [ve]; exact answer,fun j hj => (same j hj).trans (keep j hj)⟩
    rw [show 10*(d+1)+1 = 1+8+1+(10*d+1) by omega]
    exact .again guard (by rw [h.count]; omega) ev (reg.down (by decide))
      (Int.le_of_eq next.z) rest

def keyInit (r : Nat) : Cmd :=
  .seq (.op (.literal 33 0))
  (.seq (.op (.literal 34 1))
  (.seq (.op (.literal 37 r))
  (.seq (.op (.literal 38 (Cyclic.size r)))
  (.seq (.op (.literal 39 0))
  (.seq (.op (.literal 40 1))
  (.seq (.op (.add 35 30 39))
        (.op (.add 36 31 39))))))))

theorem keyInit_eval {i : Nat} (index : m 30 = i) (digits : m 31 = d)
    (reg : Addr H W 45) (fit : ∀ x : Nat, x ≤ B → Data W (x : Int))
    (dim : Cyclic.size r ≤ B) (idx : i ≤ B) (cnt : d ≤ B) :
    ∃ t, Eval H W (keyInit r) m t 8 ∧ KeyRegs t r i d 0 1 ∧
      (∀ j, j < 33 ∨ 45 < j → t j = m j) := by
  have zero : Data W 0 := (reg.down (j:=0) (by decide)).data
  have one : Data W 1 := (reg.down (j:=1) (by decide)).data
  have a₃₉ : Addr H W 39 := reg.down (by decide)
  let s₁ := write m 33 0
  let s₂ := write s₁ 34 1
  let s₃ := write s₂ 37 r
  let s₄ := write s₃ 38 (Cyclic.size r)
  let s₅ := write s₄ 39 0
  let s₆ := write s₅ 40 1
  let s₇ := write s₆ 35 i
  have e₁ : Eval H W (.op (.literal 33 0)) m s₁ 1 :=
    .op (.literal (reg.down (by decide)) zero)
  have e₂ : Eval H W (.op (.literal 34 1)) s₁ s₂ 1 :=
    .op (.literal (reg.down (by decide)) one)
  have e₃ : Eval H W (.op (.literal 37 r)) s₂ s₃ 1 :=
    .op (.literal (reg.down (by decide)) (fit r (Nat.le_trans (Cyclic.size_ge r) dim)))
  have e₄ : Eval H W (.op (.literal 38 (Cyclic.size r))) s₃ s₄ 1 :=
    .op (.literal (reg.down (by decide)) (fit _ dim))
  have e₅ : Eval H W (.op (.literal 39 0)) s₄ s₅ 1 := .op (.literal a₃₉ zero)
  have e₆ : Eval H W (.op (.literal 40 1)) s₅ s₆ 1 :=
    .op (.literal (reg.down (by decide)) one)
  have e₇ := Eval.binary .add (m:=s₆) (reg.down (j:=35) (by decide))
    (reg.down (j:=30) (by decide)) a₃₉ (fit i idx)
    (by simp [Bin.apply,s₆,s₅,s₄,s₃,s₂,s₁,write,index])
  have e₈ := Eval.binary .add (m:=s₇) (reg.down (j:=36) (by decide))
    (reg.down (j:=31) (by decide)) a₃₉ (fit d cnt)
    (by simp [Bin.apply,s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,digits])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈)))))),
    ⟨?_,?_,?_,write_same ..,?_,?_,?_,?_⟩,?_⟩
  · simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write]
  · simp [s₇,s₆,s₅,s₄,s₃,s₂,write]
  · simp [s₇,write]
  · simp [s₇,s₆,s₅,s₄,s₃,write]
  · simp [s₇,s₆,s₅,s₄,write]
  · simp [s₇,s₆,s₅,write]
  · simp [s₇,s₆,write]
  · intro j hj
    simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,show j ≠ 33 by omega,show j ≠ 34 by omega,
      show j ≠ 35 by omega,show j ≠ 36 by omega,show j ≠ 37 by omega,show j ≠ 38 by omega,
      show j ≠ 39 by omega,show j ≠ 40 by omega]

end MSSC.RAM.Flow.FoldK
