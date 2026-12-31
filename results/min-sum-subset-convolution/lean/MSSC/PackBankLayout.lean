import MSSC.PackHandshake
import MSSC.PackCyclicPlan

/-! The only resident data for a dense task are two lists of triples.
The frame permits callers to keep other arrays on either side. -/
namespace MSSC.Edition2.CyclicBank
open RAM RAM.Flow Kron RAM.Flow.MosaicK FuseK DonorK RingK

variable {a₁ b c K J digit a m H B : Nat}
    {Z : CyclicBank.Plan a₁ b c K J digit} {p : Task a₁ b} {mem : Mem}

def items (K : Nat) (d : Nat) (xs : List (Suffix.Record a m)) :=
  xs.map (Suffix.pack d (m/K+1))

def points (pos : 0 < K) (pad : Fin a) (d : Nat) (xs : List (Suffix.Record a m)) :=
  ((items K d xs).map (bundle pos pad)).map FuseK.encode

@[simp] theorem points_length (pos : 0 < K) (pad : Fin a) (d : Nat)
    (xs : List (Suffix.Record a m)) : (points pos pad d xs).length = xs.length := by
  simp only [points,items,List.length_map]

structure Stream (pos : 0 < K) (pad : Fin a) (d : Nat) (xs : List (Suffix.Record a m))
    (mem : Mem) (i base B : Nat) : Prop where
  high : 80 ≤ i
  low : i+3*xs.length ≤ base-7
  tape : HistK.Stream mem i (points pos pad d xs)
  sound : HistK.Sound B B (points pos pad d xs)

variable (Z p)
def last := origin p.base digit p.V + 8*needed Z.plan 0 p.m p.V
def row := CollectK.bank Z.plan p.base digit p.V 0 p.m

def address (z : Word c p.m) (f : Nat) (w : Int) :=
  answerAddr Z.plan p.base digit Z.hk Z.c₀ p.positive z
    (Suffix.empty (p.m/K+1)) (Suffix.insert p.d f w)

structure Ready (H B : Nat) (mem : Mem) : Prop where
  start : 87 ≤ p.base
  space : last Z p < H
  left : Stream Z.hk Z.a₀ p.d p.xs mem p.x p.base B
  right : Stream Z.hk Z.b₀ p.d p.ys mem p.y p.base B
  layerX : Suffix.Layer p.xs p.d p.A
  layerY : Suffix.Layer p.ys p.d p.B

structure Done (mem out : Mem) : Prop where
  ptr : out 29 = ↑(row Z p)
  answers : ∀ (z : Word c p.m) (f : Nat), f < 2^p.d → ones p.d f = p.A+p.B → ∀ w,
    out (address Z p z f w) = Suffix.answer p.Q Z.T p.xs p.ys p.d z f w
  frame : ∀ j, 80 ≤ j → j < p.base-7 ∨ last Z p ≤ j → out j = mem j

variable {Z p}

theorem Ready.last_base (_h : Ready Z p H B mem) : p.base ≤ last Z p := by
  unfold last origin
  omega

theorem Ready.high (h : Ready Z p H B mem) : 80 ≤ H :=
  Nat.le_trans (Nat.le_trans (by decide) h.start) (Nat.le_trans h.last_base (Nat.le_of_lt h.space))

theorem address_bounds (z : Word c p.m) (f : Nat) (w : Int) :
    row Z p ≤ address Z p z f w ∧ address Z p z f w < last Z p := by
  obtain ⟨l,h⟩ := answerAddr_bounds Z.plan p.base digit Z.hk Z.c₀ p.positive z
    (Suffix.empty (p.m/K+1)) (Suffix.insert p.d f w)
  exact ⟨l,Nat.lt_of_lt_of_le h (by unfold last;omega)⟩

end MSSC.Edition2.CyclicBank
