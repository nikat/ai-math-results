import MSSC.PackDegree
import MSSC.Powers

/-! The integral rank cost of polynomial degeneration at a fixed power. -/
namespace MSSC.Pack

variable {X Y Z α : Type} {d k n : Nat}

/-- A polynomial family of rank-one terms whose first nonzero level
recovers the specified tensor. The chosen list may iterate indices. -/
structure Formula (T : X → Y → Z → Int) where
  Idx : Type
  rows : List Idx
  degree : Nat
  order : Nat
  left : Idx → X → Int → Int
  right : Idx → Y → Int → Int
  out : Idx → Z → Int → Int
  dl : ∀ i x, Degree degree (left i x)
  dr : ∀ i y, Degree degree (right i y)
  dz : ∀ i z, Degree degree (out i z)
  exact : ∀ x y z, Leading order (T x y z) (fun q =>
    accum rows (fun i => left i x q * right i y q * out i z q))

def power (T : X → Y → Z → Int) (n : Nat)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) :=
  Tensor.product n fun i => T (x i) (y i) (z i)

namespace Formula
variable {T : X → Y → Z → Int} (F : Formula T)

def unit (T : X → Y → Z → Int) : Formula (power T 0) where
  Idx := Unit
  rows := [()]
  degree := 0
  order := 0
  left := fun _ _ _ => 1
  right := fun _ _ _ => 1
  out := fun _ _ _ => 1
  dl := fun _ _ => Degree.const 0 1
  dr := fun _ _ => Degree.const 0 1
  dz := fun _ _ => Degree.const 0 1
  exact := by
    intro x y z
    exact Leading.const 1

def extend (P : Formula (power T n)) : Formula (power T (n+1)) where
  Idx := P.Idx × F.Idx
  rows := cross P.rows F.rows
  degree := P.degree + F.degree
  order := P.order + F.order
  left := fun i x q => P.left i.1 (fun j => x j.castSucc) q * F.left i.2 (x (Fin.last n)) q
  right := fun i y q => P.right i.1 (fun j => y j.castSucc) q * F.right i.2 (y (Fin.last n)) q
  out := fun i z q => P.out i.1 (fun j => z j.castSucc) q * F.out i.2 (z (Fin.last n)) q
  dl := fun _ _ => (P.dl ..).mul (F.dl ..)
  dr := fun _ _ => (P.dr ..).mul (F.dr ..)
  dz := fun _ _ => (P.dz ..).mul (F.dz ..)
  exact := by
    intro x y z
    have h := (P.exact (fun j => x j.castSucc) (fun j => y j.castSucc)
      (fun j => z j.castSucc)).mul (F.exact (x (Fin.last n)) (y (Fin.last n)) (z (Fin.last n)))
    intro q hq
    obtain ⟨u,hu⟩ := h q hq
    refine ⟨u, Eq.trans ?_ hu⟩
    dsimp only
    rw [← accum_pairs]
    apply accum_congr
    intro i _
    ac_rfl

def iterate : (n : Nat) → Formula (power T n)
  | 0 => unit T
  | n + 1 => F.extend (iterate n)

theorem iterate_degree (n : Nat) : (F.iterate n).degree = F.degree*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (F.iterate n).degree + F.degree = _
    rw [ih, Nat.mul_succ]

theorem iterate_size (n : Nat) : (F.iterate n).rows.length = F.rows.length^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (cross (F.iterate n).rows F.rows).length = _
    rw [cross_length, ih, Nat.pow_succ]

end Formula

abbrev Slots (α : Type) := α × Nat × Nat × Nat

def indices (rows : List α) (d : Nat) : List (Slots α) :=
  let digits := List.range (d+1)
  cross rows (cross digits (cross digits digits))

theorem indices_length (rows : List α) (d : Nat) :
    (indices rows d).length = rows.length * (d+1)^3 := by
  simp only [indices, cross_length, List.length_range, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  ac_rfl

def level (p : Slots α) := p.2.1 + p.2.2.1 + p.2.2.2

def scalar (a b c : α → Nat → Int) (p : Slots α) :=
  a p.1 p.2.1 * b p.1 p.2.2.1 * c p.1 p.2.2.2

theorem indices_eval (rows : List α) (d : Nat) (a b c : α → Nat → Int) (q : Int) :
    eval (indices rows d) level (scalar a b c) q =
    accum rows (fun i => curve d (a i) q * curve d (b i) q * curve d (c i) q) := by
  let r := List.range (d+1)
  unfold eval indices
  rw [accum_product rows _ (fun i p => scalar a b c (i,p) * q^level (i,p))]
  apply accum_congr
  intro i _
  rw [Int.mul_assoc]
  change _ = accum r (fun j => a i j * q^j) *
    (accum r (fun j => b i j * q^j) * accum r (fun j => c i j * q^j))
  rw [← accum_pairs, ← accum_pairs]
  apply accum_congr
  intro p _
  simp only [level,scalar,Int.pow_add]
  ac_rfl

theorem integral {T : X → Y → Z → Int} (F : Formula (power T n)) :
    ∃ A : List (Tensor.Term X Y Z n), Tensor.Represents T A ∧
      A.length = F.rows.length * (F.degree+1)^3 := by
  let a := fun i x => Classical.choose (F.dl i x)
  let b := fun i y => Classical.choose (F.dr i y)
  let c := fun i z => Classical.choose (F.dz i z)
  let rows := indices F.rows F.degree
  let term : Slots F.Idx → Tensor.Term X Y Z n := fun p =>
    ⟨fun x => a p.1 x p.2.1, fun y => b p.1 y p.2.2.1,
     fun z => if level p = F.order then c p.1 z p.2.2.2 else 0⟩
  refine ⟨rows.map term,?_,by rw [List.length_map,indices_length]⟩
  intro x y z
  let v := scalar (fun i => a i x) (fun i => b i y) (fun i => c i z)
  have lo : Leading F.order (power T n x y z) (eval rows level v) := by
    intro q hq
    obtain ⟨e,he⟩ := F.exact x y z q hq
    refine ⟨e, Eq.trans ?_ he⟩
    unfold rows v
    rw [indices_eval]
    apply accum_congr
    intro i _
    rw [Classical.choose_spec (F.dl i x), Classical.choose_spec (F.dr i y),
      Classical.choose_spec (F.dz i z)]
  refine Eq.trans ?_ (extract lo)
  rw [List.map_map]
  apply accum_congr
  intro p _
  simp only [Function.comp_def, term, Tensor.Term.entry, v, scalar]
  split <;> simp

theorem Formula.integral_powers {T : X → Y → Z → Int} (F : Formula T) (n : Nat) :
    ∃ A : List (Tensor.Term X Y Z n), Tensor.Represents T A ∧
      A.length = F.rows.length ^ n * (F.degree*n+1)^3 := by
  simpa only [F.iterate_size, F.iterate_degree] using integral (F.iterate n)

end MSSC.Pack
