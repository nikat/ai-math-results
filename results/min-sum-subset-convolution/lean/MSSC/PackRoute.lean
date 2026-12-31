import MSSC.PackIntegral

/-! Grouped matrix products. Each column has one key for the left
input. Arbitrary key multiplicities and repeated columns are allowed. -/
namespace MSSC.Pack
open Kron
variable {X Y Z A B C X' Y' Z' : Type} {r h c f u i j k n : Nat}
  {S : X → Y → Z → Int} {T : A → B → C → Int} {U : X' → Y' → Z' → Int}

structure Route (S : X → Y → Z → Int) (r h c f : Nat) where
  Key : Type
  Col : Type
  keys : List Key
  cols : List Col
  key : Col → Key
  coverage : ∀ l ∈ cols, key l ∈ keys
  maxKeys : keys.length ≤ f
  maxCols : cols.length ≤ c
  inputRow : X → Fin r
  outputRow : Z → Fin r
  inner : X → Fin h
  left : Key → X → Int
  right : Col → Fin h → Y → Int
  out : Col → Z → Int
  eq : ∀ x y z, S x y z = if inputRow x = outputRow z then
    accum cols (fun l => left (key l) x * right l (inner x) y * out l z) else 0

namespace Route

def term (R : Route S r h c f) (x : X) (y : Y) (z : Z) (l : R.Col) :=
  if R.inputRow x = R.outputRow z then
    R.left (R.key l) x * R.right l (R.inner x) y * R.out l z
  else 0

theorem entries (R : Route S r h c f) (x : X) (y : Y) (z : Z) :
    accum R.cols (R.term x y z) = S x y z := by
  rw [R.eq]
  unfold term
  by_cases e : R.inputRow x = R.outputRow z <;> simp [e]

def select (R : Route S r h c f) (D : Select S T) : Route T r h c f where
  Key := R.Key
  Col := R.Col
  keys := R.keys
  cols := R.cols
  key := R.key
  coverage := R.coverage
  maxKeys := R.maxKeys
  maxCols := R.maxCols
  inputRow := R.inputRow ∘ D.a
  outputRow := R.outputRow ∘ D.c
  inner := R.inner ∘ D.a
  left := fun l => R.left l ∘ D.a
  right := fun l v => R.right l v ∘ D.b
  out := fun l => R.out l ∘ D.c
  eq := fun x y z => (D.eq x y z).symm.trans (R.eq ..)

def both (R : Route S r h c f) (D : Route T u i j k) :
    Route (pair S T) (r*u) (h*i) (c*j) (f*k) where
  Key := R.Key × D.Key
  Col := R.Col × D.Col
  keys := cross R.keys D.keys
  cols := cross R.cols D.cols
  key := Prod.map R.key D.key
  coverage := by
    intro l hl
    obtain ⟨a,b⟩ := cross_mem.mp hl
    exact cross_mem.mpr ⟨R.coverage _ a,D.coverage _ b⟩
  maxKeys := by rw [cross_length]; exact Nat.mul_le_mul R.maxKeys D.maxKeys
  maxCols := by rw [cross_length]; exact Nat.mul_le_mul R.maxCols D.maxCols
  inputRow := fun x => pairFin (R.inputRow x.1) (D.inputRow x.2)
  outputRow := fun z => pairFin (R.outputRow z.1) (D.outputRow z.2)
  inner := fun x => pairFin (R.inner x.1) (D.inner x.2)
  left := fun l x => R.left l.1 x.1 * D.left l.2 x.2
  right := fun l v y => R.right l.1 (leftFin v) y.1 * D.right l.2 (rightFin v) y.2
  out := fun l z => R.out l.1 z.1 * D.out l.2 z.2
  eq := by
    intro x y z
    simp only [pair,R.eq,D.eq,leftFin_pairFin,rightFin_pairFin,Prod.map,pairFin_inj]
    by_cases p : R.inputRow x.1 = R.outputRow z.1
    · by_cases t : D.inputRow x.2 = D.outputRow z.2
      · simp only [p,t,true_and,ite_true]
        rw [← accum_pairs]
        apply accum_congr
        intro l _
        ac_rfl
      · simp [t]
    · simp [p]

def unit (S : X → Y → Z → Int) : Route (power S 0) 1 1 1 1 where
  Key := Unit
  Col := Unit
  keys := [()]
  cols := [()]
  key := id
  coverage := fun _ h => h
  maxKeys := Nat.le_refl 1
  maxCols := Nat.le_refl 1
  inputRow := fun _ => 0
  outputRow := fun _ => 0
  inner := fun _ => 0
  left := fun _ _ => 1
  right := fun _ _ _ => 1
  out := fun _ _ => 1
  eq := fun _ _ _ => rfl

def powers (R : Route S r h c f) (n : Nat) :
    Route (power S n) (r^n) (h^n) (c^n) (f^n) := by
  induction n with
  | zero => exact unit _
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
    exact (ih.both R).select (Select.extend S n)

end Route
end MSSC.Pack
