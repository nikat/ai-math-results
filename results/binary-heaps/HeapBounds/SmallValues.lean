import HeapBounds.SmallData

namespace HeapBounds.Truncation.Concrete.Count.Roll.Small
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! The scalar observations are evaluated directly from the original
fifteen and thirty-one state machines. -/

def normV (x : X) : Value (normal x) :=
  Value.mean (level15.low true x) fun z =>
    match z with
    | .inl _ => Value.one
    | .inr _ => Value.zero

def hv : ∀ k x, Value (H k x)
  | 0,x => Split.small.endFee x
  | k+1,x => (Split.small.highFee true x).plus (Value.mean (level15.high true x) (hv k))

def vv (x : X) : Value (vacancy x) := Closing.bottom.clearFee true (x,base)
def fv (x : S31) : Value (Serial.fee x) :=
  (Closing.bottom.lowFee true x).plus
    (Value.mean (level31.low true x) Closing.bottom.resolveFee)

def pv (x : X) : Value (price x) :=
  Value.mean (level31.vacant true (.d x base)) fv

def dv (k : ℕ) (x : X) : Value (direct31 (Serial.read k) 0 x base) :=
  Value.mean (level31.vacant true (.d x base)) (High.upValue k)

def wv : ∀ k t, Value (Serial.wait k t)
  | 0,t => (Closing.bottom.clearFee true t).plus
      (Value.mean (level31.clear true t) Closing.bottom.endFee)
  | k+1,t => (Closing.bottom.pendingFee true t).plus
      (Value.mean (level31.pending true t) (wv k))

def eq (d n : ℤ) (p : Part) := decide (p.num*d = p.den*n)

theorem exact_eq {x : ℝ} (v : Value x) {d n : ℤ} (h : eq d n v.part = true) :
    (n:ℝ) = d*x := by
  have m : (v.part.num:ℝ)*d = v.part.den*n := by exact_mod_cast of_decide_eq_true h
  rw [← v.valid,Part.val,mul_div_assoc',eq_div_iff (by exact_mod_cast v.part.pos.ne')]
  rw [mul_comm,mul_comm (d:ℝ),m]

theorem base_one : inc 1 base = 4 := by
  have h := exact_eq (hv 1 base) (d:=1) (n:=4) (by decide +kernel)
  unfold inc
  rw [base_zero]
  norm_num at h ⊢
  exact h.symm

theorem base_two : inc 2 base = 8 := by
  have h := exact_eq (hv 2 base) (d:=1) (n:=8) (by decide +kernel)
  unfold inc
  rw [base_zero]
  norm_num at h ⊢
  exact h.symm

def check (i : ℕ) : Bool :=
  let x := unrank i
  let a := data i
  eq scale (a .normal) (normV x).part &&
  eq scale (a .zero) (hv 0 x).part &&
  eq scale (a .inc1+a .zero) (hv 1 x).part &&
  eq scale (a .inc2+a .zero) (hv 2 x).part &&
  eq scale (a .price) (pv x).part &&
  eq scale (a .vacancy) (vv x).part &&
  eq scale (a .g0) (dv 0 x).part &&
  eq (31*scale) (31*a .g1+60*a .normal) (dv 1 x).part &&
  eq (31*scale) (31*a .g2+120*a .normal) (dv 2 x).part &&
  eq (2*scale) (2*(a .adj1 + scale + a .vacancy)+a .g0+a .g1) (wv 1 (x,base)).part &&
  eq (2*scale) (2*(a .adj2 + scale + a .vacancy)+a .g0+a .g2) (wv 2 (x,base)).part

end
end HeapBounds.Truncation.Concrete.Count.Roll.Small
