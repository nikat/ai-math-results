import HeapBounds.FrequencyLayer

/-!
# Exact nonnegative rational prices

A witness contains an unnormalized fraction and a proof of its value.
Dependent indices keep the charge tied to the transition whose output
will be passed to the continuation.
-/
namespace HeapBounds.Truncation.Concrete.Count
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

structure Value (x : ℝ) where
  part : Part
  valid : part.val = x

namespace Value
variable {x y : ℝ}

def zero : Value 0 := ⟨nat 0,by simp⟩
def one : Value 1 := ⟨nat 1,by simp⟩
def ofNat (n : ℕ) : Value n := ⟨nat n,nat_val n⟩
def plus (a : Value x) (b : Value y) : Value (x+y) :=
  ⟨add a.part b.part,by rw [add_val,a.valid,b.valid]⟩

def times (a : Value x) (b : Value y) : Value (x*y) :=
  ⟨mul a.part b.part,by rw [mul_val,a.valid,b.valid]⟩

def adjust (a : Value x) (h : x = y) : Value y := ⟨a.part,a.valid.trans h⟩

def blend (n : ℕ) (p : 0 < n) (a : Value x) (b : Value y) :
    Value ((Prob.reciprocal n).combine x y) := by
  refine ⟨mul (ratio 1 n p) (add a.part (mul (nat (n-1)) b.part)),?_⟩
  simp only [add_val,mul_val,nat_val,ratio_val,a.valid,b.valid,Prob.reciprocal,Prob.combine,
    Nat.cast_sub p,Nat.cast_one]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast p.ne'
  field_simp

def fair (a : Value x) (b : Value y) : Value (Prob.half.combine x y) :=
  blend 2 (by decide) a b

def mean {S : Type} {d : Dist S} (a : Exact d) {f : S → ℝ} (b : ∀ s, Value (f s)) :
    Value (d.eval f) :=
  ⟨a.run (fun s => (b s).part),by rw [a.ok]; exact congrArg d.eval (funext fun s => (b s).valid)⟩
end Value

structure Costed {n v c p : ℕ} (a : Level n v c p) extends Ready a where
  Jfee : ∀ b x, Value (a.J b x).fee
  Kfee : ∀ b x, Value (a.K b x).fee
  Hfee : ∀ b x, Value (a.H b x).fee
  Lfee : ∀ b x, Value (a.L b x).fee
  pendingFee : ∀ b x, Value (a.pendingH b x).fee
  clearFee : ∀ b x, Value (a.clear b x).fee
  endFee : ∀ x, Value (a.finish x)

namespace Costed
open Value
variable {n v c p : ℕ} {a : Level n v c p} (r : Costed a)

def highFee (b : Bool) : ∀ x, Value (a.high b x).fee
  | .inl x => (r.Jfee b x).plus (ofNat 1)
  | .inr x => r.Hfee b x

def lowFee (b : Bool) : ∀ x, Value (a.low b x).fee
  | .inl x => blend n r.positive ((r.Jfee b x).plus (ofNat 1)) (r.Kfee b x)
  | .inr x => r.Lfee b x

def jFee (b : Bool) : ∀ x, Value (a.j b x).fee
  | .d x _ => r.highFee b x
  | .e i x _ => (r.Jfee b x).plus (ofNat (Level.bit i + 1))

def kFee (b : Bool) : ∀ x, Value (a.k b x).fee
  | .d x _ => r.lowFee b x
  | .e false x y => blend (2*n) (Nat.mul_pos (by decide) r.positive)
      (r.jFee b (.e false x y)) (r.Kfee b x)
  | .e true x y => blend (2*n) (Nat.mul_pos (by decide) r.positive)
      (r.jFee b (.e true x y)) (blend n r.positive ((r.Jfee b x).plus (ofNat 1)) (r.Kfee b x))

def hFee (b : Bool) : ∀ x, Value (a.h b x).fee
  | .u x y => fair ((r.highFee b x).plus (ofNat 2)) ((r.highFee b y).plus (ofNat 2))
  | .q x _ => (r.pendingFee (Level.delayAtQ n) x).plus (ofNat 1)

def orderedFee (b : Bool) (x y : a.S) : Value (a.orderedL b x y).fee :=
  blend (2*n+1) (Nat.succ_pos _) ((r.highFee b x).plus (ofNat 1)) (r.lowFee b x)

def surcharge {m : ℕ} (h : 0 < m) : Value (1 + (Prob.reciprocal m).val) :=
  one.plus ⟨ratio 1 m h,by simp [ratio_val,Prob.reciprocal]⟩

def lFee (hp : p ≤ v+1) (b : Bool) : ∀ x, Value (a.l hp b x).fee
  | .u x y => (fair (r.orderedFee b x y) (r.orderedFee b y x)).plus (ofNat 1)
  | .q x _ =>
    let v := r.clearFee (Level.delayAtQ n) x
    (fair v v).plus (surcharge (Nat.mul_pos (by decide) r.positive))

def finishFee : ∀ x, Value (a.finishNext x)
  | .inl (.d x y) | .inr (.u x y) => (r.endFee x).plus (r.endFee y)
  | .inl (.e _ x y) => (r.endFee (.inl x)).plus (r.endFee y)
  | .inr (.q x y) =>
    let b := Level.delayAtQ n
    ((r.clearFee b x).plus (Value.mean (r.clear b x) r.endFee)).plus (r.endFee y)

def next (hp : p ≤ v+1) : Costed (a.next hp) where
  toReady := r.toReady.next hp
  Jfee := r.jFee
  Kfee := r.kFee
  Hfee := r.hFee
  Lfee := r.lFee hp
  pendingFee b x := (r.highFee b x.1).plus (ofNat 1)
  clearFee b x := blend (2*n+1) (Nat.succ_pos _) (r.highFee b x.1) (r.lowFee b x.1)
  endFee := r.finishFee

def resolveFee : ∀ x, Value (a.resolve x).fee
  | .inl _ => zero
  | .inr t => r.clearFee true t

def resolveOut : ∀ x, Exact (a.resolve x).out
  | .inl z => Exact.point z
  | .inr t => r.clear true t

def sealedLevel : Costed a.sealBoundary where
  positive := r.positive
  J := r.J
  K := r.K
  H := r.H
  L b t := ((r.L b t).bind r.resolveOut).map Sum.inl
  pending _ x := Empty.elim x
  clear _ x := Empty.elim x
  Jfee := r.Jfee
  Kfee := r.Kfee
  Hfee := r.Hfee
  Lfee b t := (r.Lfee b t).plus (Value.mean (r.L b t) r.resolveFee)
  pendingFee _ x := Empty.elim x
  clearFee _ x := Empty.elim x
  endFee := r.endFee

def tripleCost : Costed triple where
  toReady := base
  Jfee _ _ := zero.plus (ofNat 1)
  Kfee _ _ := zero.plus (ofNat 1)
  Hfee b _ := by
    cases b
    · exact zero.plus (ofNat 3)
    · exact zero.plus (ofNat 2)
  Lfee b _ := by
    cases b
    · exact blend 3 (by decide) (zero.plus (ofNat 3)) (zero.plus (ofNat 2))
    · exact zero.plus ⟨ratio 3 2 (by decide),by norm_num [ratio_val]⟩
  pendingFee _ _ := zero.plus (ofNat 2)
  clearFee _ _ := blend 3 (by decide) (zero.plus (ofNat 1)) (zero.plus (ofNat 1))
  endFee _ := zero

def base5 : Costed layer5 := by
  have h₇ : Costed seven := tripleCost.next (by decide)
  have h₁₅ : Costed fifteen := h₇.next (by decide)
  have h₃₁ : Costed thirtyOne := h₁₅.next (by decide)
  have h₆₃ : Costed unsealed := h₃₁.next (by decide)
  exact h₆₃.sealedLevel

variable (e : IsEmpty a.Pending)

def evaluate (b : Bool) (x : a.S) : Value (((a.machine e).run b x).fee) := by
  cases b
  · exact r.lowFee true x
  · exact r.highFee true x

def advance (b : Bool) (x : a.S) : Exact (((a.machine e).run b x).out) := by
  cases b
  · exact (r.toReady.low true x).map (Sum.elim id (fun z => (e.false z).elim))
  · exact r.toReady.high true x

def word : ∀ (w : Guard.Word) (x : a.S), Value ((a.machine e).quote x w)
  | [],x => (zero.plus (r.endFee x))
  | b::w,x => ((r.evaluate e (letter b) x).plus
      (Value.mean (r.advance e (letter b) x) (word w))).adjust ((a.machine e).price x b w).symm

def price {d : Dist layer5.S} (d' : Exact d) (w : Guard.Word) :
    Value (Boundary.plainCost d w) := Value.mean d' (base5.word Boundary.sealed5 w)

end Costed
end
end HeapBounds.Truncation.Concrete.Count

#print axioms HeapBounds.Truncation.Concrete.Count.Costed.price
