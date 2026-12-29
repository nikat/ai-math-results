import HeapBounds.StakeLaw
import HeapBounds.FrequencyLaw63

/-! Five counters on one physical side. Exposure is read before a
high visit and the losing class is read after it. -/
namespace HeapBounds.Truncation.Concrete.Stake
open Boundary
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

structure V where
  mass : ℕ
  l0 : ℕ
  l1 : ℕ
  r0 : ℕ
  r1 : ℕ

inductive Slot | mass | rate (b i : Bool)

namespace V
def zero : V := ⟨0,0,0,0,0⟩
def add (x y : V) : V :=
  ⟨x.mass+y.mass,x.l0+y.l0,x.l1+y.l1,x.r0+y.r0,x.r1+y.r1⟩
def scale (k : ℕ) (x : V) : V := ⟨k*x.mass,k*x.l0,k*x.l1,k*x.r0,k*x.r1⟩
def fuse (x y : V) := add (scale x.mass y) (scale y.mass x)
def read (x : V) : Slot → ℕ
  | .mass => x.mass
  | .rate false false => x.l0
  | .rate false true => x.l1
  | .rate true false => x.r0
  | .rate true true => x.r1
def val (q : Slot) (x : V) : ℝ := x.read q

@[simp] theorem read_zero (q : Slot) : val q zero = 0 := by
  rcases q with _ | ⟨_|_,_|_⟩ <;> simp [val,read,zero]

@[simp] theorem read_add (q : Slot) (x y : V) : val q (add x y) = val q x + val q y := by
  rcases q with _ | ⟨_|_,_|_⟩ <;> simp [val,read,add]

@[simp] theorem read_scale (q : Slot) (k : ℕ) (x : V) : val q (scale k x) = k * val q x := by
  rcases q with _ | ⟨_|_,_|_⟩ <;> simp [val,read,scale]

theorem read_fuse (q : Slot) (x y : V) :
    val q (fuse x y) = val .mass x * val q y + val .mass y * val q x := by
  rw [fuse,read_add,read_scale,read_scale]
  rfl

end V

def payoff : Slot → thirtyOne.S → ℝ
  | .mass => fun _ => 1
  | .rate b i => Count.score b i.toNat

def count (x y : thirtyOne.S) (n : ℕ) : V :=
  let a := exposureClass (.d x Count.dummy)
  let b := losingClass (.d y Count.dummy)
  ⟨n,cond (a==0) n 0,cond (a==1) n 0,cond (b==0) n 0,cond (b==1) n 0⟩

def batch (x : thirtyOne.S) (n : ℕ) :=
  (level31.high true x).run V.add (fun y k => some (count x y k)) n

def leaf (x y : thirtyOne.S) : Slot → ℝ
  | .mass => 1
  | .rate false i => (Count.ind (exposureClass (.d x Count.dummy) == i.toNat)).val
  | .rate true i => (Count.ind (losingClass (.d y Count.dummy) == i.toNat)).val

theorem count_ok (x y : thirtyOne.S) (n : ℕ) (q : Slot) :
    V.val q (count x y n) = n * leaf x y q := by
  have h (b : Bool) : ((cond b n 0 : ℕ):ℝ) = n*(Count.ind b).val := by
    cases b <;> simp [Count.ind]
  rcases q with _ | ⟨_|_,_|_⟩
  · simp [V.val,V.read,count,leaf]
  all_goals exact h _

theorem leaf_ok (x : thirtyOne.S) (q : Slot) :
    (thirtyOne.high true x).out.eval (fun y => leaf x y q) = payoff q x := by
  rcases q with _ | ⟨_|_,i⟩
  · exact Dist.const _ _
  · exact Dist.const _ _
  · exact ((Count.level31.high true x).ok
      (fun y => Count.ind (losingClass (.d y Count.dummy) == i.toNat))).symm

theorem batch_ok {x : thirtyOne.S} {n : ℕ} {a : V} (h : batch x n = some a) (q : Slot) :
    V.val q a = n * payoff q x := by
  rw [← leaf_ok]
  refine (level31.high true x).ok (V.val q) _ (V.read_add q) ?_ h
  intro y k z e
  cases e
  exact count_ok x y k q

end
end HeapBounds.Truncation.Concrete.Stake
