import HeapBounds.ReflectForm

/-! Interpretation of a signed integer word table with an optional
length multiplier. The input uses a common denominator for each step,
and the output has already absorbed all step denominators. -/
namespace HeapBounds.TermCheck.PrefixData.Reflect
open Truncation.Routing.Fast Guard Guard.Letter Guard.Mark
noncomputable section

namespace I

def dot (q : ℝ) : I → Price → ℝ
  | nil, _ => 0
  | node n l r, f => n * f [] + q *
      (dot q l (fun w => f (L::w)) + dot q r (fun w => f (H::w)))

@[simp] theorem dot_add (q : ℝ) (x y : I) (f : Price) :
    dot q (add x y) f = dot q x f + dot q y f := by
  induction x generalizing y f with
  | nil => simp [add,dot]
  | node n l r hl hr =>
    cases y with
    | nil => simp [add,dot]
    | node m s t => simp only [add,dot,hl,hr,Int.cast_add]; ring

@[simp] theorem dot_mul (q : ℝ) (n : ℤ) (x : I) (f : Price) :
    dot q (mul n x) f = n * dot q x f := by
  induction x generalizing f with
  | nil => simp [mul,dot]
  | node a l r hl hr => simp only [mul,dot,hl,hr,Int.cast_mul]; ring

@[simp] theorem dot_before (q : ℝ) (a : Letter) (x : I) (f : Price) :
    dot q (before a x) f = q * dot q x (fun w => f (a::w)) := by
  cases a <;> simp [before,dot]

theorem dot_mono (q : ℝ) (n : ℤ) (w : Word) (f : Price) :
    dot q (mono n w) f = n * q^w.length * f w := by
  induction w generalizing f with
  | nil => simp [mono,dot]
  | cons a w ih =>
    rw [mono,dot_before,ih,List.length_cons,pow_succ]
    ring

theorem dot_zero (q : ℝ) (x : I) (f : Price) (h : zero x = true) :
    dot q x f = 0 := by
  induction x generalizing f with
  | nil => rfl
  | node n l r hl hr =>
    simp only [zero,Bool.and_eq_true,decide_eq_true_eq] at h
    simp [dot,h.1.1,hl _ h.1.2,hr _ h.2]

theorem dot_agrees (a b : ℤ) (x y : I) (f : Price) (h : agrees a b x y = true) :
    a * dot 1 x f = b * dot 1 y f := by
  induction x generalizing y f with
  | nil => rw [dot_zero 1 y f h]; simp [dot]
  | node n l r hl hr =>
    cases y with
    | nil => rw [dot_zero 1 _ f h]; simp [dot]
    | node m s t =>
      simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at h
      have eq : (a:ℝ) * n = (b:ℝ)*m := by exact_mod_cast h.1.1
      simp only [dot,one_mul,mul_add,← mul_assoc,eq,hl _ _ h.1.2,hr _ _ h.2]

theorem linear (q : ℝ) (x : I) (c : ℝ) (f g : Price) :
    dot q x (fun w => c * f w + g w) = c * dot q x f + dot q x g := by
  induction x generalizing f g with
  | nil => simp [dot]
  | node n l r hl hr =>
    simp only [dot]
    rw [hl (fun w => f (L::w)) (fun w => g (L::w)),
        hr (fun w => f (H::w)) (fun w => g (H::w))]
    ring

theorem dot_edges (b : Basis) (f : Price) :
    dot 1 (edges b.data) f = b.den * b.value f := by
  obtain ⟨n,pos,t⟩ := b
  have ne : (n:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  induction t with
  | nil => simp [edges,dot,Basis.value]
  | cons a t ih =>
    simp only [Basis.value,Basis.price,List.map_cons,List.sum_cons] at ih ⊢
    rw [edges,dot_add,dot_add,dot_mono,dot_mono,ih]
    simp only [Guard.Prefix.delta,Int.cast_neg,one_pow]
    field_simp
    ring

end I
end
end HeapBounds.TermCheck.PrefixData.Reflect
