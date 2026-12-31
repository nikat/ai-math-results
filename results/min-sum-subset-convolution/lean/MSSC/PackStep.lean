import MSSC.PackLinear

/-! A reduction uses finite linear combinations over the integers with
a bounded polynomial dependence on the perturbation parameter. -/
namespace MSSC.Pack
variable {X Y Z A B C : Type} {d e n : Nat}
  {S : X → Y → Z → Int} {T : A → B → C → Int}

structure Step (S : X → Y → Z → Int) (T : A → B → C → Int) where
  deg : Nat
  level : Nat
  a : A → Row X
  b : B → Row Y
  c : C → Row Z
  ha : ∀ i, Linear deg (a i)
  hb : ∀ i, Linear deg (b i)
  hc : ∀ i, Linear deg (c i)
  matchT : ∀ i j k, Leading level (T i j k)
    (fun q => a i q (fun x => b j q (fun y => c k q (S x y))))

/-- The first coordinate is untouched. This property must hold
until all independent interpolation groups have been separated. -/
structure Shared (S : X → Y → Z → Int) (T : X → B → C → Int) where
  deg : Nat
  level : Nat
  b : B → Row Y
  c : C → Row Z
  hb : ∀ i, Linear deg (b i)
  hc : ∀ i, Linear deg (c i)
  matchT : ∀ i j k, Leading level (T i j k)
    (fun q => b j q (fun y => c k q (S i y)))

def Shared.step {U : X → B → C → Int} (R : Shared S U) : Step S U where
  deg := R.deg
  level := R.level
  a := fun x _ f => f x
  b := R.b
  c := R.c
  ha := fun x => (Linear.probe x).mono (Nat.zero_le _)
  hb := R.hb
  hc := R.hc
  matchT := R.matchT

theorem Linear.lift {r : Row X} (h : Linear d r) (q a k : Int) (u v : X → Int)
    (eq : ∀ x, ∃ b, u x = a * (v x + k*b)) : ∃ b, r q u = a * (r q v + k*b) := by
  let b := fun x => Classical.choose (eq x)
  have hb : ∀ x, u x = a * (v x + k*b x) := fun x => Classical.choose_spec (eq x)
  exact ⟨r q b,by rw [funext hb,h.mul_left,h.plus,h.mul_left]⟩

theorem Leading.nest {g f : Int → Int} {t : Int} (h : Leading e t f)
    (a : Nat) (hg : ∀ q, 0 < q → ∃ b, g q = (q^(e+1))^a * (f q + q^(e+1)*b)) :
    Leading ((e+1)*a+e) t g := by
  intro q hq
  obtain ⟨b,hb⟩ := hg q hq
  obtain ⟨u,hu⟩ := h q hq
  refine ⟨u+b, ?_⟩
  rw [hb,hu,Int.pow_add q ((e+1)*a) e,Int.pow_mul,Int.pow_succ]
  grind

namespace Formula

variable (F : Formula S) (R : Step S T)

theorem reduction (i : A) (j : B) (k : C) :
    Leading ((R.level+1)*F.order+R.level) (T i j k) (fun q =>
      accum F.rows (fun l =>
        R.a i q (fun x => F.left l x (q^(R.level+1))) *
        R.b j q (fun y => F.right l y (q^(R.level+1))) *
        R.c k q (fun z => F.out l z (q^(R.level+1))))) := by
  apply (R.matchT i j k).nest F.order
  intro q pos
  let p := q^(R.level+1)
  have pp : 0 < p := Int.pow_pos pos
  have h := (R.ha i).lift q (p^F.order) p
    (fun x => R.b j q (fun y => R.c k q (fun z =>
      accum F.rows (fun l => F.left l x p * F.right l y p * F.out l z p))))
    (fun x => R.b j q (fun y => R.c k q (S x y)))
    (fun x => (R.hb j).lift q _ _ _ _
      (fun y => (R.hc k).lift q _ _ _ _ (fun z => F.exact x y z p pp)))
  obtain ⟨u,hu⟩ := h
  refine ⟨u,Eq.trans ?_ hu⟩
  simp only [(R.ha i).dist,(R.hb j).dist,(R.hc k).dist,
    (R.ha i).mul_right,(R.hb j).mul_right,(R.hb j).mul_left,(R.hc k).mul_left]
  rfl

def via : Formula T where
  Idx := F.Idx
  rows := F.rows
  degree := R.deg + (R.level+1)*F.degree
  order := (R.level+1)*F.order+R.level
  left := fun l i q => R.a i q (fun x => F.left l x (q^(R.level+1)))
  right := fun l j q => R.b j q (fun y => F.right l y (q^(R.level+1)))
  out := fun l k q => R.c k q (fun z => F.out l z (q^(R.level+1)))
  dl := fun l i => (R.ha i).degree _ (fun x => (F.dl l x).raise _)
  dr := fun l j => (R.hb j).degree _ (fun y => (F.dr l y).raise _)
  dz := fun l k => (R.hc k).degree _ (fun z => (F.dz l z).raise _)
  exact := F.reduction R

@[simp] theorem via_length : (F.via R).rows.length = F.rows.length := rfl

end Formula
end MSSC.Pack
