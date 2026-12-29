import HeapBounds.BoundaryPrices

/-!
# The three accepted pairs of classes

Two independent draws are conditioned on the joint test. Both
marginals are derived before averaging prices. This avoids any
independence assumption after acceptance.
-/
namespace HeapBounds.Truncation.Concrete
noncomputable section

namespace Dist
variable {S T : Type}

def portion (d : Dist S) (P : S → Bool) (f : S → ℝ) :=
  d.eval (fun x => indicator P x * f x)

def eqClass (i : S → ℕ) (a : ℕ) := fun x => i x == a

def triangle (i : S → ℕ) (j : T → ℕ) :=
  fun z : S × T => decide (i z.1 ≤ j z.2 ∧ j z.2 ≤ 1)

def cell (i : S → ℕ) (j : T → ℕ) (a b : ℕ) :=
  fun z : S × T => eqClass i a z.1 && eqClass j b z.2

theorem triangle_cover (i : S → ℕ) (j : T → ℕ) (z : S × T) :
    indicator (triangle i j) z = indicator (cell i j 0 0) z +
    indicator (cell i j 0 1) z + indicator (cell i j 1 1) z := by
  simp only [triangle,indicator,cell,eqClass,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  split_ifs <;> first | omega | norm_num

theorem triangle_split (d : Dist (S × T)) (i : S → ℕ) (j : T → ℕ) (f : S × T → ℝ) :
    d.portion (triangle i j) f = d.portion (cell i j 0 0) f +
      d.portion (cell i j 0 1) f + d.portion (cell i j 1 1) f := by
  simp only [portion,triangle_cover,add_mul,Dist.add]

theorem cell_price (d : Dist S) (e : Dist T) (i : S → ℕ) (j : T → ℕ)
    (a b : ℕ) (f : S → ℝ) (g : T → ℝ) :
    (d.prod e).portion (cell i j a b) (fun z => f z.1 * g z.2) =
      d.portion (eqClass i a) f * e.portion (eqClass j b) g := by
  have h (x : S) (y : T) :
      indicator (cell i j a b) (x,y) * (f x * g y) =
      (indicator (eqClass i a) x * f x) * (indicator (eqClass j b) y * g y) := by
    unfold indicator cell
    dsimp only
    cases eqClass i a x <;> cases eqClass j b y <;> simp
  simp only [portion,prod,bind,map,h,Dist.mul]
  rw [mul_comm (d.eval _),← d.mul]
  exact congrArg d.eval (funext fun _ => mul_comm _ _)

theorem portion_one (d : Dist S) (p : S → Bool) :
    d.portion p (fun _ => 1) = d.probability p := by simp [portion,probability]

theorem cell_left (d : Dist S) (e : Dist T) (i : S → ℕ) (j : T → ℕ)
    (a b : ℕ) (f : S → ℝ) :
    (d.prod e).portion (cell i j a b) (fun z => f z.1) =
      d.portion (eqClass i a) f * e.probability (eqClass j b) := by
  simpa only [portion_one,mul_one] using cell_price d e i j a b f (fun _ => 1)

theorem cell_right (d : Dist S) (e : Dist T) (i : S → ℕ) (j : T → ℕ)
    (a b : ℕ) (f : T → ℝ) :
    (d.prod e).portion (cell i j a b) (fun z => f z.2) =
      d.probability (eqClass i a) * e.portion (eqClass j b) f := by
  simpa only [portion_one,one_mul] using cell_price d e i j a b (fun _ => 1) f

open TermCheck.PrefixData

structure Frequencies (d : Dist S) (e : Dist T) (i : S → ℕ) (j : T → ℕ) : Prop where
  l0 : d.probability (eqClass i 0) = l₀
  l1 : d.probability (eqClass i 1) = l₁
  r0 : e.probability (eqClass j 0) = r₀
  r1 : e.probability (eqClass j 1) = r₁

theorem portion_eq (d : Dist S) (P : S → Bool) {a : ℝ}
    (ha : d.probability P = a) (hp : 0 < a) (f : S → ℝ) :
    d.portion P f = (d.given P).eval f * a := by
  rw [← ha,Dist.given_eval _ _ (ha.symm ▸ hp)]
  rfl

namespace Frequencies
variable {d : Dist S} {e : Dist T} {i : S → ℕ} {j : T → ℕ}
variable (h : Frequencies d e i j)
include h

theorem accepted :
    (d.prod e).probability (triangle i j) = accept6 := by
  rw [← portion_one,triangle_split]
  have v (a b : ℕ) :
      (d.prod e).portion (cell i j a b) (fun _ => 1) =
        d.probability (eqClass i a) * e.probability (eqClass j b) := by
    simpa only [portion_one] using cell_left d e i j a b (fun _ => 1)
  rw [v,v,v,h.l0,h.r0,h.l1,h.r1]
  rfl

theorem left_mean (f : S → ℝ) :
    ((d.prod e).given (triangle i j)).eval (fun z => f z.1) =
      (l₀*(r₀+r₁)/accept6)*(d.given (eqClass i 0)).eval f +
      (l₁*r₁/accept6)*(d.given (eqClass i 1)).eval f := by
  have pos : 0 < accept6 := by rw [accept6_exact]; norm_num
  have m := triangle_split (d.prod e) i j (fun z => f z.1)
  rw [portion_eq _ _ h.accepted pos,cell_left,cell_left,cell_left,h.r0,h.r1,
    portion_eq _ _ h.l0 (by norm_num [l₀]),portion_eq _ _ h.l1 (by norm_num [l₁])] at m
  apply mul_right_cancel₀ pos.ne'
  rw [m]
  field_simp

theorem right_mean (f : T → ℝ) :
    ((d.prod e).given (triangle i j)).eval (fun z => f z.2) =
      (l₀*r₀/accept6)*(e.given (eqClass j 0)).eval f +
      ((l₀+l₁)*r₁/accept6)*(e.given (eqClass j 1)).eval f := by
  have pos : 0 < accept6 := by rw [accept6_exact]; norm_num
  have m := triangle_split (d.prod e) i j (fun z => f z.2)
  rw [portion_eq _ _ h.accepted pos,cell_right,cell_right,cell_right,h.l0,h.l1,
    portion_eq _ _ h.r0 (by norm_num [r₀]),portion_eq _ _ h.r1 (by norm_num [r₁])] at m
  apply mul_right_cancel₀ pos.ne'
  rw [m]
  field_simp
  ring

end Frequencies
end Dist

namespace Boundary
open TermCheck.PrefixData

def VisitClasses := Dist.Frequencies orientedV high5 exposureClass losingClass

theorem visit_prices (h : VisitClasses) :
    layer5.selectedPrice sealed5 first6 false = acceptedLeft charges ∧
    layer5.selectedPrice sealed5 first6 true = acceptedRight charges ∧
    (orientedV.prod high5).probability accepted6 = accept6 := by
  refine ⟨?_,?_,Dist.Frequencies.accepted h⟩
  · funext w
    exact Dist.Frequencies.left_mean h (fun x => run5.quote (.inl x) w)
  · funext w
    exact Dist.Frequencies.right_mean h (fun x => run5.quote (.inl x) w)
end Boundary
end
end HeapBounds.Truncation.Concrete

#print axioms HeapBounds.Truncation.Concrete.Boundary.visit_prices
