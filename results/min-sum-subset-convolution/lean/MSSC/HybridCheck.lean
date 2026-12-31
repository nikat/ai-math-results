import MSSC.FlowScalePass

/-! Compare the input bit budget with a rational multiple of the
dimension using integer arithmetic. The two scratch registers are
outside the stored input and the refinement state. -/
namespace MSSC.RAM.Flow.Hybrid

def smallTest : Cmd :=
  .seq (.op (.literal 10 1000000))
  (.seq (.op (.mul 10 10 1))
  (.seq (.op (.literal 11 242257))
  (.seq (.op (.mul 11 11 0))
        (.op (.sub 10 10 11)))))

variable {n β k H W : Nat} {m t : Mem} {f g : Table n}

theorem small_eval (sz : m 0 = (n : Int)) (bb : m 1 = (β : Int))
    (high : 256*2^n ≤ H) (bits : n+β+30 ≤ W) :
    ∃ t, Eval H W smallTest m t 5 ∧
      t 10 = ((1000000*β : Nat) : Int) - ((242257*n : Nat) : Int) ∧
      (∀ j, j < 2 ∨ j = 8 ∨ j = 9 ∨ 64 ≤ j → t j = m j) := by
  have reg : Addr H W 11 := (Refine.end_addr n high (W:=W) (by omega)).down
    (by unfold recordAddr; omega)
  have a₁₀ : Addr H W 10 := reg.down (by decide)
  have fit (x : Int) (h : x.natAbs ≤ 1000000*(n+β+1)) : Data W x := by
    have bound : x.natAbs ≤ 2^(20+(n+β)) := by
      rw [Nat.pow_add]
      exact Nat.le_trans h (Nat.mul_le_mul (by decide) Nat.lt_two_pow_self)
    exact Nat.le_trans (Kron.width_of_pow bound) (by omega)
  let s₁ := write m 10 1000000
  let s₂ := write s₁ 10 ((1000000*β : Nat) : Int)
  let s₃ := write s₂ 11 242257
  let s₄ := write s₃ 11 ((242257*n : Nat) : Int)
  have e₁ : Eval H W (.op (.literal 10 1000000)) m s₁ 1 :=
    .op (.literal a₁₀ (fit _ (by omega)))
  have e₂ := Eval.binary .mul (m:=s₁) a₁₀ a₁₀ (reg.down (j:=1) (by decide))
    (fit (1000000*β : Nat) (by omega)) (by simp [Bin.apply,s₁,write,bb])
  have e₃ : Eval H W (.op (.literal 11 242257)) s₂ s₃ 1 :=
    .op (.literal reg (fit _ (by omega)))
  have e₄ := Eval.binary .mul (m:=s₃) reg reg (reg.down (j:=0) (by decide))
    (fit (242257*n : Nat) (by omega)) (by simp [Bin.apply,s₃,s₂,s₁,write,sz])
  have e₅ := Eval.binary .sub (m:=s₄) a₁₀ a₁₀ reg
    (fit (((1000000*β : Nat) : Int) - ((242257*n : Nat) : Int)) (by omega))
    (by simp [Bin.apply,s₄,s₃,s₂,write])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅))),write_same ..,?_⟩
  intro j hj
  simp [s₄,s₃,s₂,s₁,write,show j ≠ 10 by omega,show j ≠ 11 by omega]

theorem scaled_frame (s : Scale.Scaled β k f g m)
    (fr : ∀ j, j < 2 ∨ j = 8 ∨ j = 9 ∨ 64 ≤ j → t j = m j) :
    Scale.Scaled β k f g t := by
  have room := Pack.base_room n
  refine ⟨Scale.preserve s.toCurrent (fun j hj => fr j (by omega)),?_,?_⟩
  · exact fun i => (fr _ (by unfold Scale.start; omega)).trans (s.lword i)
  · exact fun i => (fr _ (by unfold Scale.start; omega)).trans (s.rword i)

theorem counts_scratch (h : Refine.Counts W β k f g m) :
    Refine.Counts W β k f g (write m 10 0) := by
  refine ⟨Scale.preserve h.toCurrent (fun j hj => write_other (by omega) _ _),?_,?_,?_,?_⟩
  all_goals intro i
  all_goals
    have a : recordAddr n i.val ≠ 10 := by unfold recordAddr; omega
    have b : recordAddr n i.val+1 ≠ 10 := by unfold recordAddr; omega
    have c : recordAddr n i.val+2 ≠ 10 := by unfold recordAddr; omega
    simp only [write,a,b,c,↓reduceIte]
  · exact h.zero i
  · exact h.one i
  · exact h.nonneg i
  · exact h.fits i

end MSSC.RAM.Flow.Hybrid
