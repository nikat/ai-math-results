import HeapBounds.Accepted
import HeapBounds.Pools63

/-! Exact evaluation of a finite lottery. A numerator is stored over a
positive unnormalized denominator. Taking a least common multiple at a
branch controls denominator growth without cancelling the numerator. -/
namespace HeapBounds.Truncation.Concrete.Count
noncomputable section

structure Part where
  num : ℕ
  den : ℕ
  pos : 0 < den

def nat (n : ℕ) : Part := ⟨n,1,by decide⟩
def Part.val (x : Part) : ℝ := x.num / x.den

def mul (x y : Part) : Part :=
  ⟨x.num*y.num,x.den*y.den,Nat.mul_pos x.pos y.pos⟩

def add (x y : Part) : Part :=
  let d := Nat.lcm x.den y.den
  ⟨x.num*(d/x.den)+y.num*(d/y.den),d,Nat.lcm_pos x.pos y.pos⟩

def ratio (a b : ℕ) (h : 0 < b) := Part.mk a b h

@[simp] theorem nat_val (n : ℕ) : (nat n).val = n := by simp [Part.val,nat]
@[simp] theorem mul_val (x y : Part) : (mul x y).val = x.val * y.val := by
  simp [Part.val,mul,div_mul_div_comm]

theorem adjust (x : Part) {d : ℕ} (h : x.den ∣ d) (hd : 0 < d) :
    ((x.num * (d/x.den):ℕ):ℝ)/d = x.val := by
  rw [Part.val,div_eq_div_iff (by exact_mod_cast hd.ne') (by exact_mod_cast x.pos.ne')]
  exact_mod_cast (show x.num*(d/x.den)*x.den = x.num*d by rw [mul_assoc,Nat.div_mul_cancel h])

@[simp] theorem add_val (x y : Part) : (add x y).val = x.val + y.val := by
  have p := Nat.lcm_pos x.pos y.pos
  change ((x.num*(_/x.den)+y.num*(_/y.den):ℕ):ℝ)/(Nat.lcm x.den y.den) = _
  rw [Nat.cast_add,add_div,adjust x (Nat.dvd_lcm_left _ _) p,adjust y (Nat.dvd_lcm_right _ _) p]

theorem ratio_val (a b : ℕ) (h : 0 < b) : (ratio a b h).val = (a:ℝ)/b := rfl

def check (x : Part) (a b : ℕ) := decide (x.num*b = x.den*a)

theorem checked {x : Part} {a b : ℕ} (h : check x a b = true) (hb : 0 < b) :
    x.val = (a:ℝ)/b := by
  rw [Part.val,div_eq_div_iff (by exact_mod_cast x.pos.ne') (by exact_mod_cast hb.ne'),mul_comm (a:ℝ)]
  exact_mod_cast (of_decide_eq_true h : x.num*b = x.den*a)

structure Exact {S : Type} (d : Dist S) where
  run : (S → Part) → Part
  ok : ∀ f, (run f).val = d.eval (fun x => (f x).val)
  exchange : ∀ {T : Type} (e : Dist T) (f : S → T → ℝ),
    d.eval (fun s => e.eval (f s)) = e.eval (fun t => d.eval (fun s => f s t))

namespace Exact
variable {S T : Type} {d e : Dist S}

def point (x : S) : Exact (Dist.point x) := ⟨fun f => f x, fun _ => rfl, fun _ _ => rfl⟩

def map (x : Exact d) (f : S → T) : Exact (d.map f) :=
  ⟨fun g => x.run (fun z => g (f z)),fun _ => x.ok _,fun e g => x.exchange e (fun t => g (f t))⟩

def bind (x : Exact d) {g : S → Dist T} (y : ∀ z, Exact (g z)) : Exact (d.bind g) :=
  ⟨fun f => x.run (fun z => (y z).run f), by
    intro f
    rw [x.ok]
    exact congrArg d.eval (funext fun z => (y z).ok f), by
    intro A e f
    simp only [Dist.bind, (y _).exchange]
    exact x.exchange e (fun s t => (g s).eval (fun u => f u t))⟩

def mix (a b : ℕ) (h : a ≤ b) (p : 0 < b) (x : Exact d) (y : Exact e) :
    Exact (Dist.mix (Prob.ratio a b h) d e) where
  run f := mul (ratio 1 b p) (add (mul (nat a) (x.run f)) (mul (nat (b-a)) (y.run f)))
  ok f := by
    simp only [mul_val,add_val,nat_val,ratio_val,x.ok,y.ok,Nat.cast_sub h,
      Dist.mix,Prob.ratio,Prob.combine]
    have ne : (b:ℝ) ≠ 0 := by exact_mod_cast p.ne'
    field_simp
    ring
  exchange e f := by
    simp only [Dist.mix,Prob.combine,x.exchange,y.exchange,Dist.add,Dist.mul]

def split (b : ℕ) (p : 0 < b) (x : Exact d) (y : Exact e) :
    Exact (Dist.mix (Prob.reciprocal b) d e) where
  run := (mix 1 b p p x y).run
  ok f := by
    have hp : Prob.reciprocal b = Prob.ratio 1 b p := by
      simp [Prob.reciprocal,Prob.ratio]
    rw [hp]
    exact (mix 1 b p p x y).ok f
  exchange e f := by
    simp only [Dist.mix,Prob.combine,x.exchange,y.exchange,Dist.add,Dist.mul]

def fair (x : Exact d) (y : Exact e) : Exact (Dist.mix Prob.half d e) :=
  split 2 (by decide) x y

end Exact
end
end HeapBounds.Truncation.Concrete.Count
