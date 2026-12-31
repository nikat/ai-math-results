import MSSC.PackRate

/-! Exact integer rectangular formulas after one further finite power. -/
namespace MSSC.Pack
open Kron
variable {X Y Z : Type} {S : X → Y → Z → Int} {n m r c t : Nat}

/-- Finite ordinary rank bound over the integers. -/
def Integral (S : X → Y → Z → Int) (r : Nat) :=
  ∃ (I : Type) (rows : List I) (a : I → X → Int) (b : I → Y → Int) (d : I → Z → Int),
    rows.length ≤ r ∧ ∀ x y z, accum rows (fun i => a i x * b i y * d i z) = S x y z

theorem Integral.budget (h : Integral S r) : Budget S r := by
  obtain ⟨I,rows,a,b,d,le,e⟩ := h
  exact ⟨⟨I,rows,0,0,fun i x _ => a i x,fun i y _ => b i y,fun i z _ => d i z,
      fun _ _ => Degree.const _ _,fun _ _ => Degree.const _ _,fun _ _ => Degree.const _ _,
      by intro x y z; rw [← e]; exact Leading.const _⟩,le⟩

theorem Integral.select {A B C : Type} {T : A → B → C → Int}
    (h : Integral S r) (D : Select S T) : Integral T r := by
  obtain ⟨I,rows,a,b,d,le,e⟩ := h
  exact ⟨I,rows,fun i => a i ∘ D.a,fun i => b i ∘ D.b,fun i => d i ∘ D.c,le,
    fun x y z => (e _ _ _).trans (D.eq x y z)⟩

theorem integer_power (F : Formula S) (h : F.rows.length < r) :
    ∃ n, 0 < n ∧ Integral (power S n) (r^n) := by
  obtain ⟨n,hn,le⟩ := overhead F.degree h
  obtain ⟨A,e,l⟩ := F.integral_powers n
  exact ⟨n,hn,_,A,Tensor.Term.left,Tensor.Term.right,Tensor.Term.output,
    Nat.le_trans (Nat.le_of_eq l) le,e⟩

theorem product_test (p : Fin n → Prop) [DecidablePred p] :
    Tensor.product n (fun i => if p i then 1 else 0) =
      if ∀ i, p i then 1 else 0 := by
  induction n with
  | zero =>
    have e : ∀ i, p i := fun i => i.elim0
    simp [Tensor.product,e]
  | succ n ih =>
    have b : (∀ i, p i) ↔ (∀ i : Fin n, p i.castSucc) ∧ p (Fin.last n) := by
      constructor
      · exact fun h => ⟨fun i => h _,h _⟩
      · intro e i
        cases i using Fin.lastCases with
        | last => exact e.2
        | cast j => exact e.1 j
    rw [Tensor.product,ih (fun i => p i.castSucc)]
    grind

theorem digits {a b : Fin (r^n)} : (∀ i, unindex a i = unindex b i) ↔ a=b :=
  ⟨fun h => (index_unindex a).symm.trans ((congrArg index (funext h)).trans (index_unindex b)),
   fun e _ => by rw [e]⟩

def rectangle_power (r c t n : Nat) :
    Select (power (rectangle r c t) n) (rectangle (r^n) (c^n) (t^n)) where
  a := fun p i => (unindex p.1 i,unindex p.2 i)
  b := fun p i => (unindex p.1 i,unindex p.2 i)
  c := fun p i => (unindex p.1 i,unindex p.2 i)
  eq := by
    intro x y z
    simp only [power,rectangle,product_test]
    have e : (∀ i, unindex x.1 i = unindex z.1 i ∧ unindex x.2 i = unindex y.1 i ∧
        unindex y.2 i = unindex z.2 i) ↔ x.1=z.1 ∧ x.2=y.1 ∧ y.2=z.2 :=
      ⟨fun h => ⟨digits.mp (fun i => (h i).1),digits.mp (fun i => (h i).2.1),
        digits.mp (fun i => (h i).2.2)⟩,fun h i =>
        ⟨digits.mpr h.1 i,digits.mpr h.2.1 i,digits.mpr h.2.2 i⟩⟩
    simp only [e]

def rectangle_pad {a b d : Nat} (ha : a ≤ r) (hb : b ≤ c) (hd : d ≤ t) :
    Select (rectangle r c t) (rectangle a b d) where
  a := fun x => (x.1.castLE ha,x.2.castLE hd)
  b := fun y => (y.1.castLE hd,y.2.castLE hb)
  c := fun z => (z.1.castLE ha,z.2.castLE hb)
  eq := by intro x y z; simp only [rectangle,← Fin.val_inj,Fin.val_castLE]

/-- This form has integer coefficients on all three legs. There is no
global scaling factor, denominator, or polynomial perturbation. -/
theorem integral_rate (A B C P : Nat) (pa : 0 < A) (pb : 0 < B) (pc : 0 < C)
    (h : (A*B+B*C+C*A)^2 < 4*A*B*C*P) :
    ∃ m, 0 < m ∧ Integral (rectangle (2^(m*A)) (2^(m*B)) (2^(m*C))) (2^(m*P)) := by
  obtain ⟨m,pm,F,f⟩ := rectangular_rate A B C P pa pb pc h
  obtain ⟨n,pn,g⟩ := integer_power F f
  have u := g.select (rectangle_power _ _ _ _)
  have e : ∀ x, (2^(m*x))^n = (2:Nat)^(m*n*x) := by
    intro x
    rw [← Nat.pow_mul,Nat.mul_right_comm]
  rw [e,e,e,e] at u
  exact ⟨m*n,Nat.mul_pos pm pn,u⟩

end MSSC.Pack
