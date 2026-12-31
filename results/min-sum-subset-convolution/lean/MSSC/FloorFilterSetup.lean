import MSSC.FloorFilterWinner
import MSSC.ExactSetupLog

/-! Compute the square search range from B in register 56 and p in 57.
The logarithm is computed by repeated division by two. -/

namespace MSSC.FloorFilter
open MSSC.RAM.Flow

variable {H W B p : Nat} {m : Mem}

def setupCmd : Cmd :=
  .seq (.op (.mul 59 56 57))
  (.seq (.op (.add 59 59 57))
  (.seq (.op (.add 62 59 2))
  (.seq (.op (.literal 60 2))
  (.seq Exact.logCmd
  (.seq (.op (.literal 61 64))
  (.seq (.op (.mul 58 61 59))
  (.seq (.op (.mul 58 58 63))
        (.op (.mul 50 58 58)))))))))

def setupCost (B p : Nat) := 4*((B*p+p).log2+1)+10

theorem setup_eval (z : m 2 = 0) (o : m 3 = 1) (b : m 56 = B) (r : m 57 = p)
    (pos : 0 < p) (reg : Addr H W 63) (fits : Data W ((upper B p * upper B p : Nat) : Int)) :
    ∃ t, Eval H W setupCmd m t (setupCost B p) ∧
      t 58 = upper B p ∧ t 50 = ↑(upper B p * upper B p : Nat) ∧
      ∀ j, j ≠ 50 → j < 58 ∨ 63 < j → t j = m j := by
  let K := B*p+p
  let U := upper B p
  have kpos : 0 < K := Nat.lt_of_lt_of_le pos (Nat.le_add_left _ _)
  have mul : 64*K ≤ U := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hu : 0 < U := by omega
  have square := Nat.le_mul_of_pos_right U hu
  have small (i : Nat) (h : i ≤ U) : Data W (i : Int) :=
    data_of_bound fits (Nat.le_trans h square)
  have room : K.log2+3 ≤ W := by
    have h := Nat.log2_self_le (Nat.ne_of_gt kpos)
    have x : Data W ((2^(K.log2+1) : Nat) : Int) := small _ (by rw [Nat.pow_succ]; omega)
    change (2^(K.log2+1) : Nat).log2+2 ≤ W at x
    rw [Nat.log2_two_pow] at x
    exact x
  have r₂ : Addr H W 2 := reg.down (by decide)
  have r₅₀ : Addr H W 50 := reg.down (by decide)
  have r₅₆ : Addr H W 56 := reg.down (by decide)
  have r₅₇ : Addr H W 57 := reg.down (by decide)
  have r₅₈ : Addr H W 58 := reg.down (by decide)
  have r₅₉ : Addr H W 59 := reg.down (by decide)
  have r₆₀ : Addr H W 60 := reg.down (by decide)
  have r₆₁ : Addr H W 61 := reg.down (by decide)
  have r₆₂ : Addr H W 62 := reg.down (by decide)
  let m₁ := write m 59 (B*p : Nat)
  let m₂ := write m₁ 59 K
  let m₃ := write m₂ 62 K
  let m₄ := write m₃ 60 2
  have e₁ := Eval.binary .mul (m:=m) r₅₉ r₅₆ r₅₇ (small (B*p) (by unfold K at mul; omega))
    (by simp [Bin.apply,b,r])
  have e₂ := Eval.binary .add (m:=m₁) r₅₉ r₅₉ r₅₇ (small K (by omega))
    (by simp [Bin.apply,m₁,write,r,K])
  have e₃ := Eval.binary .add (m:=m₂) r₆₂ r₅₉ r₂ (small K (by omega))
    (by simp [Bin.apply,m₂,m₁,write,z])
  have e₄ : Eval H W (.op (.literal 60 2)) m₃ m₄ 1 := .op (.literal r₆₀ r₂.data)
  obtain ⟨v,ev,len,save⟩ := Exact.log_eval (m:=m₄) (by simp [m₄,m₃,m₂,m₁,write,z])
    (by simp [m₄,m₃,m₂,m₁,write,o]) (write_same ..) (by simp [m₄,m₃,write]) kpos reg room
  let v₁ := write v 61 64
  let v₂ := write v₁ 58 (64*K : Nat)
  let v₃ := write v₂ 58 U
  have e₅ : Eval H W (.op (.literal 61 64)) v v₁ 1 :=
    .op (.literal r₆₁ (small 64 (by omega)))
  have vm : v 59 = K := (save 59 (by decide) (by decide)).trans (by simp [m₄,m₃,m₂,write])
  have e₆ := Eval.binary .mul (m:=v₁) r₅₈ r₆₁ r₅₉ (small (64*K) mul)
    (by simp [Bin.apply,v₁,write,vm])
  have e₇ := Eval.binary .mul (m:=v₂) r₅₈ r₅₈ reg (small U (Nat.le_refl _))
    (by simp only [Bin.apply,write_same,v₂,v₁,write_other (show 63 ≠ 58 by decide),
      write_other (show 63 ≠ 61 by decide),len]; rw [← Int.natCast_mul]; rfl)
  have e₈ := Eval.binary .mul (m:=v₃) r₅₀ r₅₈ r₅₈ fits (by
    rw [Bin.apply,Int.natCast_mul]; simp [v₃,U])
  unfold setupCost
  rw [show 4*((B*p+p).log2+1)+10 =
    1+(1+(1+(1+(4*(K.log2+1)+2+(1+(1+(1+1))))))) by unfold K; omega]
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (ev.seq (e₅.seq (e₆.seq (e₇.seq e₈))))))),
    ?_,write_same ..,?_⟩
  · simp [v₃,write,U]
  · intro j neat away
    simp [v₃,v₂,v₁,m₄,m₃,m₂,m₁,write,neat,show j ≠ 58 by omega,show j ≠ 59 by omega,
      show j ≠ 60 by omega,show j ≠ 61 by omega,show j ≠ 62 by omega,save j (by omega) (by omega)]

end MSSC.FloorFilter
