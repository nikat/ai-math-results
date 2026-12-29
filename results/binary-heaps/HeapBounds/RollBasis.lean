import HeapBounds.RollField

/-! Seven observations on the 31-key child. The two correction prices
replace three terminal prices, which are recovered by linearity. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


inductive Field
  | fee | reg | h0 | h1 | h2 | a1 | a2
  deriving DecidableEq

def observe : Field → S31 → ℝ
  | .fee => Serial.fee
  | .reg => Serial.regular
  | .h0 => Serial.read 0
  | .h1 => Serial.read 1
  | .h2 => Serial.read 2
  | .a1 => correction 1
  | .a2 => correction 2

abbrev Data := Pay → ℤ

def seed (z : Field) (l r : Pay → ℝ) : ℝ :=
  match z with
  | .fee => l .price + 15/31*(r .vacancy - vacancy base)
  | .reg => (1+30*l .normal)/31
  | .h0 => l .g0 + r .zero
  | .h1 => l .g1 + r .zero + 15/31*l .normal*r .inc1
  | .h2 => l .g2 + r .zero + 15/31*l .normal*r .inc2
  | .a1 => 30/31 * cross (l .oa1) ((1-l .normal)*r .adj1)
      (l .on) (r .inc1) (l .oi1) (r .normal)
  | .a2 => 30/31 * cross (l .oa2) ((1-l .normal)*r .adj2)
      (l .on) (r .inc2) (l .oi2) (r .normal)

theorem initial_seed (z : Field) (x y : X) :
    direct31 (observe z) 0 x y =
      seed z (fun t => pay t x) (fun t => pay t y) := by
  cases z with
  | fee => exact fee_seed x y
  | reg => exact regular_seed x y
  | h0 =>
    change direct31 (Serial.read 0) 0 x y = Gk 0 x + H 0 y
    rw [read_seed,inc,sub_self,mul_zero,add_zero]
  | h1 => exact read_seed 1 x y
  | h2 => exact read_seed 2 x y
  | a1 => exact change_seed 1 x y
  | a2 => exact change_seed 2 x y

theorem seed_average (z : Field) (a b : Dist X) :
    pairs a b (direct31 (observe z) 0) =
      seed z (fun t => a.eval (pay t)) (fun t => b.eval (pay t)) := by
  have f := funext fun x => funext (initial_seed z x)
  rw [f,pairs]
  cases z <;>
    simp only [seed,cross,div_eq_mul_inv,Dist.add,Dist.mul,Dist.scale_right,Dist.const,Dist.sub]

def directGrid (z : Field) (x y : X) :=
  grid (low fifteen) (Dist.point x) (Dist.point y) (direct31 (observe z) 0)

theorem initial_amount (z : Field) (x y : X) (i j : ℕ) :
    directGrid z x y i j = seed z (amount x i) (amount y j) := by
  rw [directGrid,grid,seed_average]
  have e (s : X) (m : ℕ) :
      (fun t => (orbit (low fifteen) (Dist.point s) m).eval (pay t)) = amount s m := by
    funext t
    rw [← walk_eval]
    rfl
  rw [e,e]

def charge (s : ℤ) := 1922*s*s

def cell (s baseFee : ℤ) (z : Field) (l r : Data) : ℤ :=
  match z with
  | .fee => 62*s*(31*l .price + 15*(r .vacancy - baseFee))
  | .reg => 62*s*(s + 30*l .normal)
  | .h0 => 1922*s*(l .g0 + r .zero)
  | .h1 => 1922*s*(l .g1 + r .zero) + 930*l .normal*r .inc1
  | .h2 => 1922*s*(l .g2 + r .zero) + 930*l .normal*r .inc2
  | .a1 => 930*(s*l .oa1 + (s-l .normal)*r .adj1) -
      225*(l .on*r .inc1 + l .oi1*r .normal)
  | .a2 => 930*(s*l .oa2 + (s-l .normal)*r .adj2) -
      225*(l .on*r .inc2 + l .oi2*r .normal)

theorem cell_eq {s baseFee : ℤ} (hb : (baseFee : ℝ) = s * vacancy base) (z : Field)
    {l r : Data} {x y : X} {i j : ℕ}
    (hl : ∀ p, (l p : ℝ) = s*amount x i p) (hr : ∀ p, (r p : ℝ) = s*amount y j p) :
    (cell s baseFee z l r : ℝ) = charge s * directGrid z x y i j := by
  rw [initial_amount,charge]
  cases z <;> simp only [cell,seed,cross] <;>
    push_cast <;> simp only [hl,hr,hb] <;> ring

end
end HeapBounds.Truncation.Concrete.Count.Roll

