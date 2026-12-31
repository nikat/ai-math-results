import MSSC.FloorFilterOffsets
import MSSC.PackVector
import MSSC.PackRole

/-! The input consists of three parallel arrays of widths, moduli and
multipliers. The bit budget and validity are semantic bounds, not
additional tables provided to the program. -/

namespace MSSC.FloorFilter.Packed
open MSSC.Filter MSSC.Select

open MSSC.Edition2

variable {I J : Type} {S : Scope I} {D : Scope J} {p : J → I}
    {cs : I → List Lane} {j : I → Nat} {c : I → Lane}

structure Input (S : Scope I) (cs : I → List Lane) : Prop where
  widths : VectorRead S (fun i => (cs i).map Prod.fst)
  moduli : VectorRead S (fun i => (cs i).map fun a => a.2.1)
  factors : VectorRead S (fun i => (cs i).map fun a => a.2.2)
  short : Poly S.n (fun i => bits (cs i))
  valid : ∀ i, Good (cs i)

structure Access (S : Scope I) (c : I → Lane) : Prop where
  width : Reads S (fun i => (c i).1)
  modulus : Reads S (fun i => (c i).2.1)
  factor : Reads S (fun i => (c i).2.2)
  small : Poly S.n (fun i => (c i).1)
  pos : ∀ i, 0 < (c i).2.1

theorem Input.view (h : Input S cs) (a : View S D p) : Input D (fun y => cs (p y)) :=
  ⟨h.widths.view a,h.moduli.view a,h.factors.view a,h.short.view a,fun _ => h.valid _⟩

theorem Input.length (h : Input S cs) : Reads S (fun i => (cs i).length) :=
  h.widths.length.congr fun _ => List.length_map _

theorem Input.size (h : Input S cs) : Poly S.n (fun i => (cs i).length) :=
  h.widths.size.le fun _ => Nat.le_of_eq (List.length_map _).symm

theorem bits_add (u v : List Lane) : bits (u++v) = bits u + bits v := by
  simp only [bits,List.length_append,List.map_append,List.sum_append]
  omega

theorem bits_cons (c : Lane) (cs : List Lane) :
    bits (c::cs) = c.1+5+bits cs := by
  simp only [bits,List.map_cons,List.sum_cons,List.length_cons]
  omega

theorem bits_drop (cs : List Lane) (j : Nat) : bits (cs.drop j) ≤ bits cs := by
  have h := bits_add (cs.take j) (cs.drop j)
  rw [List.take_append_drop] at h
  omega

theorem get_at {f : Lane → Nat} (h : VectorRead S (fun i => (cs i).map f))
    (a : Reads S j) (b : ∀ i, j i < (cs i).length) :
    Reads S (fun i => f ((cs i)[j i]'(b i))) := by
  apply (h.read a).congr
  intro i
  rw [List.getElem?_map,List.getElem?_eq_getElem (b i)]
  rfl

theorem Input.get (h : Input S cs) (a : Reads S j) (b : ∀ i, j i < (cs i).length) :
    Access S (fun i => (cs i)[j i]'(b i)) := by
  refine ⟨get_at h.widths a b,get_at h.moduli a b,get_at h.factors a b,h.short.le ?_,
    fun i => h.valid i _ (List.getElem_mem (b i))⟩
  intro i
  have t := bits_drop (cs i) (j i)
  rw [List.drop_eq_getElem_cons (b i),bits_cons] at t
  omega

theorem Access.rad (h : Access S c) : Reads S (fun i => radix (c i).1) :=
  (Reads.const S 8).mul ((Reads.const S 2).power h.width h.small)

theorem Access.base_read (h : Access S c) : Reads S (fun i => base (c i)) :=
  (Reads.const S 4).mul h.rad

theorem Access.digit_read (h : Access S c) {x : I → Int} (v : Read S x) :
    Reads S (fun i => value (c i) (x i)) :=
  (Read.digit h.rad h.modulus h.factor v).toNat

theorem Access.choice (h : Access S c) (a : Reads S j) :
    Reads S (fun i => choiceAt (radix (c i).1) (j i)) :=
  ((a.ite_lt (.const _ 2) h.rad ((Reads.const S 2).mul h.rad)).sub (.const _ 1)).add
    (a.mod (.const _ 2))

/-- Process the array in reverse, reading one valid index per step.
The result at index j is computed from the one at j+1. -/
theorem Input.backward (h : Input S cs) (v : I → Nat → Nat)
    (start : ∀ i, v i (cs i).length = 0)
    (bound : ∀ i j, v i j ≤ volume (cs i))
    (step : ∀ {U : Type} {T : Scope U} {f : U → I}, View S T f →
      ∀ k : U → Nat, Reads T k → (∀ u, k u < (cs (f u)).length) →
      Reads T (fun u => v (f u) (k u+1)) → Reads T (fun u => v (f u) (k u))) :
    Reads S (fun i => v i 0) := by
  let n := fun i => (cs i).length
  let d := fun i t => (v i (n i-t) : Int)
  have main : Read S (fun i => d i (n i)) := by
    apply Read.fold (d:=d) h.length h.size
    · exact (Reads.const S 0).congr fun i => (start i).symm
    let a := View.fold S n d
    have sz : Short (fun i : Cursor n => S.n i.1) (fun i => d i.1 i.2.val) :=
      short_of_power (h.short.pre (fun i : Cursor n => i.1)) (fun i => bound _ _)
    have acc : Reads (S.fold n d) (fun i => v i.1 (n i.1-i.2.val)) :=
      Read.acc (S:=S) (d:=d) sz
    have idx := (h.length.view a).sub ((Read.fold_index h.length d).add (.const _ 1))
    let k := fun i : Cursor n => n i.1-(i.2.val+1)
    have ok : ∀ i, k i < (cs i.1).length := by
      intro i
      change k i < n i.1
      have := i.2.isLt
      unfold k; omega
    apply step a k idx ok
    apply acc.congr
    intro i
    have b : n i.1 - i.2.val = k i + 1 := by
      have := i.2.isLt
      unfold k; omega
    rw [b]
  exact main.congr fun i => by simp [d]

end MSSC.FloorFilter.Packed
