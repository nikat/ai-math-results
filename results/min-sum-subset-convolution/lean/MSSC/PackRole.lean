import MSSC.PackReadout

/-! Every permutation of the three roles uses the same original
arrays. The complement on the output role is part of the generated
program. -/
namespace MSSC.Edition2
open RAM RAM.Flow Covering
variable {I : Type} {S : Scope I} {g : Nat} {q : I → Tape g}

theorem Read.neg {z : I → Int} (a : Read S z) : Read S (fun x => -z x) :=
  ((Read.literal S 0).sub a).congr fun _ => Int.zero_sub _

theorem Read.digit {p a b v : I → Int} (rp : Read S p) (rb : Read S b)
    (ra : Read S a) (rv : Read S v) :
    Read S (fun x => Filter.digit (p x) (b x) (a x) (v x)) :=
  (rp.mul ((ra.mul rv).mod rb)).div rb

namespace Tape
variable (t : Tape g)
def value := roleValue t.β t.left t.right t.k (AxisK.minima t.n t.m)
def digit := roleBit t.β t.left t.right t.k
def X := roleX t.β t.left t.right t.k (AxisK.minima t.n t.m)
def Y := roleY t.β t.left t.right t.k (AxisK.minima t.n t.m)
def Z := roleZ t.β t.left t.right t.k (AxisK.minima t.n t.m)
end Tape

namespace Live
variable {i : (x : I) → Index (q x).n}

theorem comp (h : Live S q) (idx : Reads S (fun x => (i x).val)) :
    Reads S (fun x => (complement (i x)).val) :=
  ((h.count.sub (.const _ 1)).sub idx).congr fun x => (AxisK.complement_val (i x)).symm

theorem role (h : Live S q) (idx : Reads S (fun x => (i x).val)) (j : Tint) :
    Read S (fun x => (q x).value j (i x)) ∧ Read S (fun x => (q x).digit j (i x)) := by
  have all : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases all with rfl | rfl | rfl
  · have a := h.firstWord (i:=i) idx
    exact ⟨(a.div (.literal _ 2)).congr fun x =>
      (Scale.word_parts _ _ _ _).1,(a.mod (.literal _ 2)).congr fun x =>
      (Scale.word_parts _ _ _ _).2⟩
  · have a := h.secondWord (i:=i) idx
    exact ⟨(a.div (.literal _ 2)).congr fun x =>
      (Scale.word_parts _ _ _ _).1,(a.mod (.literal _ 2)).congr fun x =>
      (Scale.word_parts _ _ _ _).2⟩
  · exact ⟨(h.minima (i:=fun x => complement (i x)) (h.comp (i:=i) idx)).neg,Read.literal _ 0⟩

theorem roles (h : Live S q) (idx : Reads S (fun x => (i x).val)) (r : Roles) :
    Read S (fun x => (q x).X r (i x)) ∧ Read S (fun x => (q x).Y r (i x)) ∧
      Read S (fun x => (q x).Z r (i x)) :=
  ⟨(h.role (i:=i) idx (r.inv 0)).1,(h.role (i:=i) idx (r.inv 1)).1,
    (h.role (i:=fun x => complement (i x)) (h.comp (i:=i) idx) (r.inv 2)).1.neg⟩

end Live
end MSSC.Edition2
