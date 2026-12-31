import MSSC.FlowLayout

/-!
Prepare the unrelocated portion of the input for copying. The first
62 cells of the tables have already been saved by the prologue. When
the tables fit in that prefix, clamp the remaining count to zero.
-/
namespace MSSC.RAM.Flow.Copy
open Pack

private def clamp : Cmd := .branch 4 2 .skip (.op (.literal 4 0))

def setup : Cmd :=
  .seq pointer
  (.seq (.op (.literal 2 0))
  (.seq (.op (.literal 3 1))
  (.seq (.op (.literal 5 64))
  (.seq (.op (.div 4 25 5))
  (.seq (.op (.literal 6 62))
  (.seq (.op (.sub 4 4 6))
  (.seq (.op (.add 6 25 6)) clamp)))))))

private theorem clamp_eval {H W : Nat} {m : Mem} {c : Nat}
    (zero : m 2 = 0) (diff : m 4 = (c : Int)-62) (reg : Addr H W 4) :
    Eval H W clamp m (write m 4 ((c-62 : Nat) : Int)) 2 := by
  by_cases pos : 0 < m 4
  · have same : write m 4 ((c-62 : Nat) : Int) = m := by
      funext i
      by_cases h : i = 4
      · subst i; rw [write_same]; omega
      · exact write_other h _ _
    rw [same]
    exact Eval.thenPos reg pos (.skip _) (reg.down (by decide)) (by omega)
  · rw [show ((c-62 : Nat) : Int) = 0 by omega]
    exact Eval.elseNonpos reg (by omega) (.op (.literal reg (reg.down (j:=0) (by decide)).data))

theorem setup_eval {n H W : Nat} {m : Mem}
    (sz : m 0 = n) (last : Addr H W (base n+62)) :
    ∃ t k, k ≤ 4*n+20 ∧ Eval H W setup m t k ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 4 = ↑(2*2^n-62 : Nat) ∧ t 5 = 64 ∧
      t 6 = ↑(base n+62 : Nat) ∧ t 25 = base n ∧
      (∀ j, j < 2 ∨ 64 ≤ j → t j = m j) := by
  have room := base_room n
  obtain ⟨s,ptr,_,_,dst,keep⟩ := pointer_eval sz (last.down (by omega))
  have r₂ : Addr H W 2 := last.down (by omega)
  have r₃ : Addr H W 3 := last.down (by omega)
  have r₄ : Addr H W 4 := last.down (by omega)
  have r₅ : Addr H W 5 := last.down (by omega)
  have r₆ : Addr H W 6 := last.down (by omega)
  have r₂₅ : Addr H W 25 := last.down (by omega)
  let c := 2*2^n
  have cap : Addr H W c := last.down (by unfold c; omega)
  have diff : Data W ((c : Int)-62) :=
    (last.down (j:=((c : Int)-62).natAbs) (by unfold c; omega)).width
  let s₁ := write s 2 0
  let s₂ := write s₁ 3 1
  let s₃ := write s₂ 5 64
  let s₄ := write s₃ 4 c
  let s₅ := write s₄ 6 62
  let s₆ := write s₅ 4 ((c : Int)-62)
  let s₇ := write s₆ 6 ((base n+62 : Nat) : Int)
  have e₁ : Eval H W (.op (.literal 2 0)) s s₁ 1 :=
    .op (.literal r₂ (last.down (j:=0) (by omega)).data)
  have e₂ : Eval H W (.op (.literal 3 1)) s₁ s₂ 1 :=
    .op (.literal r₃ (last.down (j:=1) (by omega)).data)
  have e₃ : Eval H W (.op (.literal 5 64)) s₂ s₃ 1 :=
    .op (.literal r₅ (last.down (j:=64) (by omega)).data)
  have e₄ := Eval.binary .div (m:=s₃) r₄ r₂₅ r₅ cap.data (by
    simp only [Bin.apply,s₃,s₂,s₁,write]
    simp [dst,base,c]
    omega)
  have e₅ : Eval H W (.op (.literal 6 62)) s₄ s₅ 1 :=
    .op (.literal r₆ (last.down (j:=62) (by omega)).data)
  have e₆ := Eval.binary .sub (m:=s₅) r₄ r₄ r₆ diff (by simp [Bin.apply,s₅,s₄,write])
  have e₇ := Eval.binary .add (m:=s₆) r₆ r₂₅ r₆ last.data (by
    simp [Bin.apply,s₆,s₅,s₄,s₃,s₂,s₁,write,dst])
  have e₈ := clamp_eval (m:=s₇) (c:=c) (by simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write])
    (by simp [s₇,s₆,write]) r₄
  refine ⟨_,_,?_,ptr.seq (e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈))))))),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · omega
  · simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write]
  · simp [s₇,s₆,s₅,s₄,s₃,s₂,write]
  · exact write_same ..
  · simp [s₇,s₆,s₅,s₄,s₃,write]
  · simp [s₇,write]
  · simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,dst]
  · intro j hj
    have h₂ : j ≠ 2 := by omega
    have h₃ : j ≠ 3 := by omega
    have h₄ : j ≠ 4 := by omega
    have h₅ : j ≠ 5 := by omega
    have h₆ : j ≠ 6 := by omega
    simp [s₇,s₆,s₅,s₄,s₃,s₂,s₁,write,h₂,h₃,h₄,h₅,h₆,
      keep j h₃ h₅ (by omega) (by omega)]

end MSSC.RAM.Flow.Copy
