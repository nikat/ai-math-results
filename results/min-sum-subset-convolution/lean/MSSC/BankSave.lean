import MSSC.BankState

/-! Spill the seven live registers in descending address order before
the dense computation reuses them. Register 11 is the moving cursor. -/
namespace MSSC.RAM.Flow.BankK

variable {H W x : Nat} {m v : Mem}

private def slot : Nat → Nat
  | 1 => 24
  | 2 => 25
  | 3 => 32
  | 4 => 40
  | 5 => 41
  | 6 => 42
  | _ => 29

private structure Spill (v m : Mem) (x s k : Nat) : Prop where
  ptr : m s = ↑(x-k : Nat)
  saved : ∀ j, 1 ≤ j → j ≤ k → m (x-j) = v (slot j)
  frame : ∀ j, j ≠ 11 → j < x-7 ∨ x ≤ j → m j = v j

private def put (s i : Nat) : Cmd := .seq (.op (.sub 11 s 3)) (.op (.store 11 i))

private theorem put_eval {s k : Nat} (rd : Spill v m x s k) (one : v 3 = 1)
    (fit : Data W (v (slot (k+1)))) (lo : 87 ≤ x) (last : Addr H W x)
    (src : s ≤ 49) (lt : k < 7) :
    ∃ t, Eval H W (put s (slot (k+1))) m t 2 ∧ Spill v t x 11 (k+1) := by
  have reg : 24 ≤ slot (k+1) ∧ slot (k+1) ≤ 42 := by unfold slot; split <;> decide
  have cur := last.down (j:=11) (by omega)
  have next := last.down (j:=x-(k+1)) (by omega)
  have e₁ := Eval.binary .sub (m:=m) cur (last.down (j:=s) (by omega))
    (last.down (j:=3) (by omega)) next.data (by
      simp [Bin.apply,rd.ptr,rd.frame 3 (by decide) (by omega),one]
      omega)
  let u := write m 11 (x-(k+1) : Nat)
  have e₂ := Eval.store (m:=u) cur (last.down (j:=slot (k+1)) (by omega)) next fit
    (write_same ..) (by simp [u,write,show slot (k+1) ≠ 11 by omega,
      rd.frame (slot (k+1)) (by omega) (by omega)])
  refine ⟨_,e₁.seq e₂,?_,?_,?_⟩
  · simp [write,u,show 11 ≠ x-(k+1) by omega]
  · intro j hj top
    by_cases eq : j = k+1
    · subst j; exact write_same ..
    · simp [u,write,show x-j ≠ x-(k+1) by omega,show x-j ≠ 11 by omega,
        rd.saved j hj (by omega)]
  · intro j ne away
    simp [u,write,ne,show j ≠ x-(k+1) by omega,rd.frame j ne away]

def save : Cmd :=
  .seq (put 49 24)
  (.seq (put 11 25)
  (.seq (put 11 32)
  (.seq (put 11 40)
  (.seq (put 11 41)
  (.seq (put 11 42) (put 11 29))))))

theorem save_eval (base : v 49 = x) (one : v 3 = 1) (fit : Fit W v)
    (lo : 87 ≤ x) (last : Addr H W x) :
    ∃ t, Eval H W save v t 14 ∧ Saved v t x ∧
      (∀ j, j ≠ 11 → j < x-7 ∨ x ≤ j → t j = v j) := by
  have init : Spill v v x 49 0 := ⟨base,fun _ _ _ => by omega,fun _ _ _ => rfl⟩
  obtain ⟨t₁,e₁,h₁⟩ := put_eval init one fit.ptr lo last (by decide) (by decide)
  obtain ⟨t₂,e₂,h₂⟩ := put_eval h₁ one fit.len lo last (by decide) (by decide)
  obtain ⟨t₃,e₃,h₃⟩ := put_eval h₂ one fit.bits lo last (by decide) (by decide)
  obtain ⟨t₄,e₄,h₄⟩ := put_eval h₃ one fit.left lo last (by decide) (by decide)
  obtain ⟨t₅,e₅,h₅⟩ := put_eval h₄ one fit.right lo last (by decide) (by decide)
  obtain ⟨t₆,e₆,h₆⟩ := put_eval h₅ one fit.target lo last (by decide) (by decide)
  obtain ⟨t₇,e₇,h₇⟩ := put_eval h₆ one fit.power lo last (by decide) (by decide)
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq e₇))))),?_,h₇.frame⟩
  exact ⟨h₇.saved 1 (by decide) (by decide),h₇.saved 2 (by decide) (by decide),
    h₇.saved 3 (by decide) (by decide),h₇.saved 4 (by decide) (by decide),
    h₇.saved 5 (by decide) (by decide),h₇.saved 6 (by decide) (by decide),
    h₇.saved 7 (by decide) (by decide)⟩

end MSSC.RAM.Flow.BankK
