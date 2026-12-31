import MSSC.ExactPickRAM
import MSSC.ExactSequence

/-! Compose the candidate scans. A stage consumes the current modulus
in register 60 and the current potential denominator in 61. Both
registers are updated from the winning trial before the next stage. -/
namespace MSSC.RAM.Flow.Exact
open MSSC.ExactFilter MSSC.Joint

def stage (c : Cmd) : Cmd :=
  .seq (.op (.add 50 59 2))
  (.seq (scanCmd c)
  (.seq (.op (.mul 60 60 52)) (.op (.mul 61 61 58))))

def stages (c : Nat → Cmd) : Nat → Cmd
  | 0 => .skip
  | j+1 => .seq (stage (c j)) (stages c j)

def control (R : Nat → Prop) (j : Nat) : Prop := R j ∨ 56 ≤ j ∧ j ≤ 61
def Preserve (R : Nat → Prop) (s t : Mem) : Prop :=
  ∀ j, R j → j ≠ 2 → j ≠ 3 → j < 50 ∨ (55 < j ∧ j ≠ 60 ∧ j ≠ 61) → t j = s j

structure Registers (B u m Q : Nat) (s : Mem) : Prop where
  zero : s 2 = 0
  one : s 3 = 1
  step : s 58 = u
  size : s 59 = limit (B*u)
  modulus : s 60 = Q
  denominator : s 61 = m

variable {s t : Mem} {D B A m Q u H W T : Nat} {g P : Pool} {rest : List Pool}
    {R : Nat → Prop} {c : Cmd}

def stageCost (B u T : Nat) := limit (B*u)*(T+15)+9

def StageWorker (c : Cmd) (D A m Q B u H W T : Nat)
    (g P : Pool) (rest : List Pool) (R : Nat → Prop) (s : Mem) : Prop :=
  Scorer c (capped D A (m*u) Q g P rest) (limit (B*u)) H W T (control R)
    (write s 50 (limit (B*u)))

theorem stage_eval (h : Bound D B A m Q (g::P::rest)) (move : Moving P)
    (hb : 0 < B) (hu : 0 < u) (worker : StageWorker c D A m Q B u H W T g P rest R s)
    (reg : Addr H W 61) (width : Data W (limit (B*u) : Int))
    (bits : ∀ p : Nat, p ≤ limit (B*u) → Data W ((Q*p : Nat) : Int))
    (den : Data W ((m*u : Nat) : Int)) (state : Registers B u m Q s) :
    let p := pick D B A m Q u g P rest
    ∃ t l, l ≤ stageCost B u T ∧ Eval H W (stage c) s t l ∧
      Registers B u (m*u) (Q*p) t ∧ Preserve R s t ∧
      (0 < p ∧ p ≤ limit (B*u)) ∧ Bound D B A (m*u) (Q*p) (g::rest) := by
  let p := pick D B A m Q u g P rest
  have init := Eval.binary .add (m:=s) (reg.down (j:=50) (by decide))
    (reg.down (j:=59) (by decide)) (reg.down (j:=2) (by decide))
    width (by simp [Bin.apply,state.zero,state.size])
  obtain ⟨x,l,le,run,idx,_,_,fr,z,o,range,_,next⟩ :=
    pick_eval h move hb hu worker (reg.down (by decide)) width (write_same ..)
  have keep (j : Nat) (hj : 56 ≤ j ∧ j ≤ 61) : x j = s j :=
    (fr j (.inr hj) (by omega) (by omega) (by omega)).trans (write_other (by omega) _ _)
  have a := reg.down (j:=60) (by decide)
  have mult := Eval.binary .mul (m:=x) a a (reg.down (j:=52) (by decide)) (bits p range.2)
    (by simp only [Bin.apply,idx,keep 60 (by decide),state.modulus,Int.natCast_mul]; rfl)
  let y := write x 60 ((Q*p : Nat) : Int)
  have step := Eval.binary .mul (m:=y) reg reg (reg.down (j:=58) (by decide)) den
    (by simp [y,write,Bin.apply,keep 61 (by decide),keep 58 (by decide),state.denominator,state.step])
  refine ⟨_,_,by unfold stageCost; omega,init.seq (run.seq (mult.seq step)),?_,?_,range,next⟩
  · constructor <;> simp [y,p,write,z,o,keep 58 (by decide),keep 59 (by decide),state.step,state.size]
  · intro j hj a b d
    rw [write_other (by omega),show y j = x j from write_other (i:=60) (by omega) _ _,fr j (.inl hj) a b (by omega),
      write_other (by omega)]

end MSSC.RAM.Flow.Exact
