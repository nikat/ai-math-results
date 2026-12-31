import MSSC.ExactCore
import MSSC.ScoreCap

/-! Pool counts are consumed immediately. The retained region contains
the trial input. Registers 50 to 53 and 56 to 61 belong to the caller. -/
namespace MSSC.RAM.Flow.ScoreK
open Joint ExactFilter

variable {H W T D Q M u A N B d p j x : Nat} {m v t s : Mem} {R : Nat → Prop}
  {P g : Pool} {ps : List Pool} {c : Cmd} {reader : Nat → Cmd}

def Quiet (R : Nat → Prop) := ∀ i, R i →
  (i < 2 ∨ i = 8 ∨ i = 9 ∨ 15 < i) ∧ i ≠ 46 ∧
  (i < 50 ∨ 55 < i) ∧ i ≠ 62 ∧ i ≠ 63

def Anchor (R : Nat → Prop) (s t : Mem) := ∀ i, R i → t i = s i

def kept (R : Nat → Prop) (i : Nat) :=
  R i ∨ i = 46 ∨ 50 ≤ i ∧ i ≤ 53 ∨ 56 ≤ i ∧ i ≤ 63

def Frame (R : Nat → Prop) (m t : Mem) := ∀ i, kept R i → t i = m i

theorem Frame.trans (h : Frame R m v) (f : Frame R v t) : Frame R m t :=
  fun i hi => (f i hi).trans (h i hi)

theorem Anchor.after (h : Anchor R s m) (f : Frame R m t) : Anchor R s t :=
  fun i hi => (f i (.inl hi)).trans (h i hi)

theorem quiet_reg (clean : Quiet R) (i : Nat) (hi : kept R i) :
    (i < 11 ∨ 15 < i) ∧ i ≠ 54 ∧ i ≠ 55 := by
  rcases hi with hi | hi
  · have := clean i hi
    omega
  · omega

/-- The genuine reader receives its capacity. A moving reader obtains
its own capacity from the map table. Both leave the count in 27. -/
def Reader (c : Cmd) (knownCap : Bool) (P : Pool) (Q H W T : Nat) (R : Nat → Prop) (s : Mem) :=
  ∀ m, Anchor R s m → m 2 = 0 → m 3 = 1 → m 46 = Q → (knownCap = true → m 55 = P.cap) →
    ∃ t l, l ≤ T ∧ Eval H W c m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 27 = ↑(count Q P) ∧ t 55 = P.cap ∧ t 54 = m 54 ∧ Frame R m t

def Readers (reader : Nat → Cmd) (Q H W T : Nat) (R : Nat → Prop) (s : Mem) : List Pool → Prop
  | [] => True
  | P::ps => Reader (reader ps.length) false P Q H W T R s ∧ Readers reader Q H W T R s ps

def points (D Q : Nat) (P : Pool) := count Q P * (D / max 1 P.cap)

def sum (D Q : Nat) (ps : List Pool) := value Q (flatten D ps)

theorem sum_nil : sum D Q [] = 0 := rfl

theorem sum_cons : sum D Q (P::ps) = points D Q P + sum D Q ps := by
  rw [sum,sum,← mass_sieve,← mass_sieve,sieve,List.map_cons,mass_cons]
  rfl

theorem data_le (ok : Data W (N : Int)) (le : x ≤ N) : Data W (x : Int) :=
  (Addr.down (H:=N+1) (i:=N) ⟨Nat.le_refl _,ok⟩ le).data

end MSSC.RAM.Flow.ScoreK
