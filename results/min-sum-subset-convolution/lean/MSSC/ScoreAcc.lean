import MSSC.ScoreTypes
import MSSC.ScoreWeight

/-! Add one weighted count, then process the remaining moving maps
in the same order as the exact filter's list of pools. -/
namespace MSSC.RAM.Flow.ScoreK
open Joint ExactFilter

variable {H W T D Q M u A N B d p j x : Nat} {m v t s : Mem} {R : Nat → Prop}
  {P g : Pool} {ps : List Pool} {c : Cmd} {reader : Nat → Cmd}

theorem weight_step (clean : Quiet R) (z : m 2 = 0) (one : m 3 = 1)
    (denom : m 63 = D) (cap : m 55 = P.cap) (cnt : m 27 = ↑(count Q P)) (acc : m 54 = x)
    (regs : Addr H W 79) (dd : Data W (D : Int)) (total : Data W ↑(x+points D Q P : Nat)) :
    ∃ t l, l ≤ 5 ∧ Eval H W weight m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 54 = ↑(x+points D Q P : Nat) ∧ Frame R m t := by
  obtain ⟨t,l,time,ev,out,fr⟩ := weight_eval z one denom cap cnt acc regs dd total
  refine ⟨_,_,time,ev,(fr 2 (by decide) (by decide)).trans z,
    (fr 3 (by decide) (by decide)).trans one,out,?_⟩
  intro j hj
  have ok := quiet_reg clean j hj
  exact fr j ok.1 ok.2.1

def tail (reader : Nat → Cmd) : Nat → Cmd
  | 0 => .skip
  | j+1 => .seq (reader j) (.seq weight (tail reader j))

theorem tail_eval (jobs : Readers reader Q H W T R s ps)
    (clean : Quiet R) (entry : Anchor R s m) (z : m 2 = 0) (one : m 3 = 1)
    (modulus : m 46 = Q) (denom : m 63 = D) (acc : m 54 = x)
    (regs : Addr H W 79) (dd : Data W (D : Int)) (total : Data W ↑(x+sum D Q ps : Nat)) :
    ∃ t l, l ≤ ps.length*(T+5) ∧ Eval H W (tail reader ps.length) m t l ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 54 = ↑(x+sum D Q ps : Nat) ∧ Frame R m t := by
  induction ps generalizing m x with
  | nil => exact ⟨m,0,Nat.zero_le _,.skip _,z,one,acc,fun _ _ => rfl⟩
  | cons P ps ih =>
    obtain ⟨now,rest⟩ := jobs
    obtain ⟨v,l,time,run,z',one',cnt,cap,same,fr⟩ := now m entry z one modulus (by simp)
    rw [sum_cons,← Nat.add_assoc] at total
    obtain ⟨w,k,lim,ev,zero,unit,num,keep⟩ :=
      weight_step clean z' one' ((fr 63 (by unfold kept; omega)).trans denom)
        cap cnt (same.trans acc) regs dd (data_le total (Nat.le_add_right ..))
    have both := fr.trans keep
    obtain ⟨t,j,price,done,zt,ot,out,save⟩ :=
      ih rest (entry.after both) zero unit ((both 46 (.inr (.inl rfl))).trans modulus)
        ((both 63 (by unfold kept; omega)).trans denom) num total
    refine ⟨_,_,?_,run.seq (ev.seq done),zt,ot,?_,both.trans save⟩
    · rw [List.length_cons,Nat.succ_mul]; omega
    · rw [sum_cons,← Nat.add_assoc]; exact out

end MSSC.RAM.Flow.ScoreK
