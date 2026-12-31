import MSSC.ReplayWidth

/-! Materialize the three filter axes from the scaled state. Only the
permutation and the number of stages are constants of the command. -/
namespace MSSC.RAM.Flow.ReplayK
open Covering ScoreK

variable {n β k H W : Nat} {f g : Table n} {m : Mem}

def configure (ρ : Roles) (J : Nat) : Cmd :=
  .seq (.op (.literal 37 (ρ.inv 0).val))
  (.seq (.op (.literal 38 (ρ.inv 1).val))
  (.seq (.op (.literal 39 (ρ.inv 2).val))
  (.seq (.op (.literal 4 (24*J+1 : Nat)))
  (.seq (.op (.literal 49 2))
  (.seq (.op (.add 49 49 0))
  (.seq (.op (.add 49 49 1))
  (.seq (.op (.mul 49 4 49)) (.op (.add 49 49 0)))))))))

theorem configure_eval (ρ : Roles) (J : Nat) (dim : m 0 = n) (bound : m 1 = β)
    (regs : Addr H W 49) (bits : trialBits n β J + 2 ≤ W) :
    ∃ t, Eval H W (configure ρ J) m t 9 ∧ AxisK.Permutation t ρ ∧
      t 49 = ↑(trialBits n β J) ∧
      (∀ j, j ≠ 4 → (j < 37 ∨ 39 < j) → j ≠ 49 → t j = m j) := by
  have r₀ := regs.down (j:=0) (by decide)
  have r₁ := regs.down (j:=1) (by decide)
  have r₄ := regs.down (j:=4) (by decide)
  have r₃₇ := regs.down (j:=37) (by decide)
  have r₃₈ := regs.down (j:=38) (by decide)
  have r₃₉ := regs.down (j:=39) (by decide)
  have role (i : Tint) : Data W ((ρ.inv i).val : Int) :=
    (regs.down (Nat.le_trans (Nat.le_of_lt (ρ.inv i).isLt) (by decide : 3 ≤ 49))).data
  have fit (v : Nat) (le : v ≤ trialBits n β J) : Data W (v : Int) :=
    Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self v) 2) (by omega)
  have coeff := Nat.le_mul_of_pos_right (24*J+1) (show 0 < n+β+2 by omega)
  have base := Nat.le_mul_of_pos_left (n+β+2) (show 0 < 24*J+1 by omega)
  let u₁ := write m 37 (ρ.inv 0).val
  let u₂ := write u₁ 38 (ρ.inv 1).val
  let u₃ := write u₂ 39 (ρ.inv 2).val
  let u₄ := write u₃ 4 (24*J+1 : Nat)
  let u₅ := write u₄ 49 2
  let u₆ := write u₅ 49 (n+2 : Nat)
  let u₇ := write u₆ 49 (n+β+2 : Nat)
  let u₈ := write u₇ 49 ((24*J+1)*(n+β+2) : Nat)
  have e₁ : Eval H W (.op (.literal 37 (ρ.inv 0).val)) m u₁ 1 := .op (.literal r₃₇ (role 0))
  have e₂ : Eval H W (.op (.literal 38 (ρ.inv 1).val)) u₁ u₂ 1 := .op (.literal r₃₈ (role 1))
  have e₃ : Eval H W (.op (.literal 39 (ρ.inv 2).val)) u₂ u₃ 1 := .op (.literal r₃₉ (role 2))
  have e₄ : Eval H W (.op (.literal 4 (24*J+1 : Nat))) u₃ u₄ 1 :=
    .op (.literal r₄ (fit _ (by unfold trialBits; omega)))
  have e₅ : Eval H W (.op (.literal 49 2)) u₄ u₅ 1 :=
    .op (.literal regs (regs.down (j:=2) (by decide)).data)
  have e₆ := Eval.binary .add (m:=u₅) regs regs r₀ (fit (n+2) (by unfold trialBits; omega))
    (by simp [Bin.apply,u₅,u₄,u₃,u₂,u₁,write,dim]; omega)
  have e₇ := Eval.binary .add (m:=u₆) regs regs r₁ (fit (n+β+2) (by unfold trialBits; omega))
    (by simp [Bin.apply,u₆,u₅,u₄,u₃,u₂,u₁,write,bound]; omega)
  have e₈ := Eval.binary .mul (m:=u₇) regs r₄ regs
    (fit ((24*J+1)*(n+β+2)) (Nat.le_add_right ..))
    (by simp [Bin.apply,u₇,u₆,u₅,u₄,write])
  have e₉ := Eval.binary .add (m:=u₈) regs regs r₀ (fit _ (Nat.le_refl _))
    (by simp [Bin.apply,u₈,u₇,u₆,u₅,u₄,u₃,u₂,u₁,write,dim,trialBits])
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq e₉))))))),
    ?_,write_same ..,?_⟩
  · constructor <;> simp [u₈,u₇,u₆,u₅,u₄,u₃,u₂,u₁,write]
  · intro j h₄ hj h₄₉
    simp [u₈,u₇,u₆,u₅,u₄,u₃,u₂,u₁,write,h₄,h₄₉,show j ≠ 37 by omega,
      show j ≠ 38 by omega,show j ≠ 39 by omega]

def axes (ρ : Roles) (J : Nat) := Cmd.seq (configure ρ J) AxisK.command

def axesCost (n β : Nat) := 9 + AxisK.cost n β

theorem axes_eval (ρ : Roles) (J : Nat) (scaled : Scale.Scaled β k f g m) (hk : k ≤ β)
    (last : Addr H W (135*2^n)) (bits : AxisK.digits n β (trialBits n β J)+4 ≤ W) :
    ∃ v l, l ≤ axesCost n β ∧ Eval H W (axes ρ J) m v l ∧
      AxisK.Prepared β k (trialBits n β J) f g (AxisK.minima n m) ρ v ∧
      ∀ j, 135*2^n ≤ j → v j = m j := by
  have pos := Nat.two_pow_pos n
  obtain ⟨u,init,role,num,frame⟩ := configure_eval ρ J scaled.arrays.size scaled.arrays.bits
    (last.down (by omega)) (by unfold AxisK.digits at bits; omega)
  obtain ⟨su,height⟩ := AxisK.scaled_frame scaled (t:=u)
    (fun i hi => frame i (by omega) (by omega) (by omega))
  obtain ⟨v,l,le,run,vals,head,sv,same,keep⟩ := AxisK.command_eval su hk role num last bits
  rw [height] at vals
  refine ⟨_,_,Nat.add_le_add_left le 9,init.seq run,⟨sv,same.trans height,head,vals⟩,?_⟩
  intro j hj
  exact (keep j (by unfold AxisK.safe; omega) (.inr hj)).trans
    (frame j (by omega) (by omega) (by omega))

open SpliceK ArchiveK Covering.Bundle LetterK MosaicK

variable {s r w K N digit J : Nat} {L : Spec s r}
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (sheets : (i : Nat) → i < J → Sheet n i K w L)
    (ps : List (Part n)) (β cap : Nat)

theorem axes_space :
    Addr (peak Z sheets ps β cap+1) (width Z sheets ps β cap) (135*2^n) ∧
    AxisK.digits n β (trialBits n β J)+4 ≤ width Z sheets ps β cap := by
  constructor
  · apply (end_addr Z sheets ps β cap).down
    apply Nat.le_trans _ (input_le Z sheets ps β cap)
    have h := Layout.next Z sheets ps
    unfold Layout.floor ArchiveK.bottom ArchiveK.top Layout.d at h
    unfold inputEnd Layout.x
    omega
  · unfold width scoreWidth AxisK.digits Exact.filterWidth
    omega

end MSSC.RAM.Flow.ReplayK
