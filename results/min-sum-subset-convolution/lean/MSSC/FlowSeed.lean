import MSSC.FlowLayout
import MSSC.FlowZero

/-!
Set up the record count, stride and cursor for a refinement pass.
The refinement state in registers 8 and 9 survives setup. To clear
the records, multiply the count by the stride before entering Zero.
-/
namespace MSSC.RAM.Flow.Refine
open Pack

def seed : Cmd :=
  .seq pointer
  (.seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.literal 5 128))
  (.seq (.op (.div 4 25 5))
  (.seq (.op (.literal 12 3))
  (.seq (.op (.mul 5 4 12))
  (.seq (.op (.literal 11 64))
  (.seq (.op (.add 5 11 5))
        (.op (.literal 11 2))))))))))

def clear : Cmd := .seq seed (.seq (.op (.mul 4 4 12)) Zero.code)

private theorem pointer_addr (n : Nat) {H W : Nat} (high : 256*2^n ≤ H) (bits : n+10 ≤ W) :
    Addr H W (base n) := by
  have h := base_addr n
  have last : Addr H W (base n+62) :=
    ⟨Nat.le_trans h.high high,Nat.le_trans h.width bits⟩
  exact last.down (Nat.le_add_right ..)

theorem end_addr (n : Nat) {H W : Nat} (high : 256*2^n ≤ H) (bits : n+10 ≤ W) :
    Addr H W (recordAddr n (2^n)) :=
  (pointer_addr n high bits).down (by unfold recordAddr; have := base_room n; omega)

theorem seed_eval {n H W : Nat} {m : Mem} (sz : m 0 = n)
    (high : 256*2^n ≤ H) (bits : n+10 ≤ W) :
    ∃ t k, k ≤ 4*n+20 ∧ Eval H W seed m t k ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 4 = ↑(2^n : Nat) ∧ t 5 = ↑(recordAddr n 0) ∧
      t 11 = 2 ∧ t 12 = 3 ∧
      (∀ i, i < 2 ∨ i = 8 ∨ i = 9 ∨ 64 ≤ i → t i = m i) := by
  have reg := pointer_addr n high bits
  have room := base_room n
  have pos := Nat.two_pow_pos n
  have minBase : 128 ≤ base n := by unfold base; omega
  obtain ⟨s,ptr,_,_,dst,keep⟩ := pointer_eval sz reg
  have r₂ : Addr H W 2 := reg.down (by omega)
  have r₃ : Addr H W 3 := reg.down (by omega)
  have r₄ : Addr H W 4 := reg.down (by omega)
  have r₅ : Addr H W 5 := reg.down (by omega)
  have r₁₁ : Addr H W 11 := reg.down (by omega)
  have r₁₂ : Addr H W 12 := reg.down (by omega)
  have r₂₅ : Addr H W 25 := reg.down (by omega)
  have count : Addr H W (2^n) := reg.down (by omega)
  have span : Addr H W (3*2^n) := reg.down (by omega)
  have start : Addr H W (recordAddr n 0) := reg.down (by unfold recordAddr; omega)
  let s₁ := write s 2 0
  let s₂ := write s₁ 3 1
  let s₃ := write s₂ 5 128
  let s₄ := write s₃ 4 ((2^n : Nat) : Int)
  let s₅ := write s₄ 12 3
  let s₆ := write s₅ 5 ((3*2^n : Nat) : Int)
  let s₇ := write s₆ 11 64
  let s₈ := write s₇ 5 (recordAddr n 0)
  have e₁ : Eval H W (.op (.literal 2 0)) s s₁ 1 :=
    .op (.literal r₂ (reg.down (j:=0) (by omega)).data)
  have e₂ : Eval H W (.op (.literal 3 1)) s₁ s₂ 1 :=
    .op (.literal r₃ (reg.down (j:=1) (by omega)).data)
  have e₃ : Eval H W (.op (.literal 5 128)) s₂ s₃ 1 :=
    .op (.literal r₅ (reg.down minBase).data)
  have e₄ := Eval.binary .div (m:=s₃) r₄ r₂₅ r₅ count.data (by
    simp [Bin.apply,s₃,s₂,s₁,write,dst,base])
  have e₅ : Eval H W (.op (.literal 12 3)) s₄ s₅ 1 := .op (.literal r₁₂ r₃.data)
  have e₆ := Eval.binary .mul (m:=s₅) r₅ r₄ r₁₂ span.data (by
    simp [Bin.apply,s₅,s₄,write,Int.mul_comm])
  have e₇ : Eval H W (.op (.literal 11 64)) s₆ s₇ 1 :=
    .op (.literal r₁₁ (reg.down (j:=64) (by omega)).data)
  have e₈ := Eval.binary .add (m:=s₇) r₅ r₁₁ r₅ start.data (by
    simp [Bin.apply,s₇,s₆,write,recordAddr])
  have e₉ : Eval H W (.op (.literal 11 2)) s₈ (write s₈ 11 2) 1 := .op (.literal r₁₁ r₂.data)
  refine ⟨_,_,?_,ptr.seq (e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq e₉)))))))),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · omega
  · simp [s₈,s₇,s₆,s₅,s₄,s₃,s₂,s₁,write]
  · simp [s₈,s₇,s₆,s₅,s₄,s₃,s₂,write]
  · simp [s₈,s₇,s₆,s₅,s₄,write]
  · simp [s₈,write]
  · exact write_same ..
  · simp [s₈,s₇,s₆,s₅,write]
  · intro i hi
    have h₂ : i ≠ 2 := by omega
    have h₃ : i ≠ 3 := by omega
    have h₄ : i ≠ 4 := by omega
    have h₅ : i ≠ 5 := by omega
    have h₁₁ : i ≠ 11 := by omega
    have h₁₂ : i ≠ 12 := by omega
    simp [s₈,s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,h₂,h₃,h₄,h₅,h₁₁,h₁₂,
      keep i h₃ h₅ (by omega) (by omega)]

theorem clear_eval {n H W : Nat} {m : Mem} (sz : m 0 = n)
    (high : 256*2^n ≤ H) (bits : n+10 ≤ W) :
    ∃ t k, k ≤ 4*n+22+15*2^n ∧ Eval H W clear m t k ∧
      (∀ i, recordAddr n 0 ≤ i → i < recordAddr n (2^n) → t i = 0) ∧
      (∀ i, i < 2 ∨ recordAddr n (2^n) ≤ i → t i = m i) := by
  obtain ⟨s,k,le,init,z,o,cnt,start,_,stride,keep⟩ := seed_eval sz high bits
  have last := end_addr n high bits
  have far : 64 ≤ recordAddr n 0 := by unfold recordAddr; omega
  have endpoint : recordAddr n 0 + 3*2^n = recordAddr n (2^n) := by unfold recordAddr; omega
  rw [←endpoint] at last
  have r₄ : Addr H W 4 := last.down (by omega)
  have r₁₂ : Addr H W 12 := last.down (by omega)
  have len : Addr H W (3*2^n) := last.down (by omega)
  let u := write s 4 ((3*2^n : Nat) : Int)
  have mul := Eval.binary .mul (m:=s) r₄ r₄ r₁₂ len.data (by
    simp [Bin.apply,cnt,stride,Int.mul_comm])
  have header : Scatter.Header u (3*2^n) (recordAddr n 0) :=
    ⟨by simp [u,write,z],by simp [u,write,o],write_same ..,by simp [u,write,start]⟩
  obtain ⟨t,ev,_,cells,lo⟩ := Zero.eval header (by omega) last
    (last.down (j:=0) (by omega)).data
  refine ⟨_,_,?_,init.seq (mul.seq ev),?_,?_⟩
  · omega
  · intro i h₁ h₂
    rw [cells i (by omega),ite_eq_left (by omega)]
  · intro i hi
    rcases hi with a|b
    · rw [lo i a,show u i = s i from write_other (by omega) _ _,keep i (Or.inl a)]
    · rw [cells i (by omega),ite_eq_right (by omega),
        show u i = s i from write_other (by omega) _ _,keep i (by omega)]

end MSSC.RAM.Flow.Refine
