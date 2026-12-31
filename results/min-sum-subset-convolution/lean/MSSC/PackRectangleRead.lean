import MSSC.PackKeyRectangle

/-! A nonempty opposite side supplies a representative row or
column. In the empty case the numerical query is immaterial and the
fixed program uses position zero. -/
namespace MSSC.Edition2.Dense.Rectangle
open Block

variable {m d r : Nat} {p : Sheet m d r} {I U : Type} {S : Scope I} {D : Scope U}
    {q : U → I} {v : I → Pattern p} {u : ∀ i, Rectangle (v i)}

structure Input (S : Scope I) {v : I → Pattern p} (u : ∀ i, Rectangle (v i)) : Prop where
  pat : Pattern.Input S v
  second : Reads S (fun i => (v i).z.j)
  address : Reads S (fun i => (u i).a.val)
  left : Reads S (fun i => (u i).left)
  right : Reads S (fun i => (u i).right)
  get : ∀ {U : Type} {D : Scope U} {q : U → I}, Extends S D q →
    ∀ (x : ∀ j, Fin (u (q j)).left) (y : ∀ j, Fin (u (q j)).right),
      Reads D (fun j => (x j).val) → Reads D (fun j => (y j).val) →
        Reads D (fun j => ((u (q j)).place (x j) (y j)).val) ∧
        Reads D (fun j => ((u (q j)).cut (x j) (y j)).val)

theorem read_sample {k : I → Nat} {f : ∀ i, Fin (k i) → Nat}
    (count : Reads S k)
    (g : ∀ {U : Type} {D : Scope U} {q : U → I}, Extends S D q →
      ∀ (j : ∀ x, Fin (k (q x))), Reads D (fun x => (j x).val) →
        Reads D (fun x => f (q x) (j x))) :
    Reads S (fun i => sample (f i)) := by
  apply Read.test (v:=fun i => (sample (f i):Int)) count
  · let T := {i // 0 < (k i:Int)}
    have pos (i : T) : 0 < k i.val := Int.ofNat_lt.mp i.property
    have c := (View.pre S (@Subtype.val I (fun i => 0 < (k i:Int)))).extendsTo
    exact Read.congr (g c (fun i => ⟨0,pos i⟩) (Reads.const _ 0))
      (fun i => by rw [sample,dite_eq_left (pos i)])
  · exact (Read.literal _ 0).congr fun i => by
      have h : ¬ 0 < k i.val := fun e => Int.not_lt.mpr i.property (Int.ofNat_lt.mpr e)
      rw [sample,dite_eq_right h];rfl

namespace Input
variable (h : Input S u)
include h

theorem grow (ctx : Extends S D q) :
    Input D (v:=fun i => v (q i)) (fun i => u (q i)) :=
  ⟨h.pat.grow ctx,h.second.grow ctx,h.address.grow ctx,h.left.grow ctx,h.right.grow ctx,
   fun c => h.get (ctx.trans c)⟩

theorem X (x : ∀ i, Fin (u i).left) (idx : Reads S (fun i => (x i).val)) :
    Reads S (fun i => (u i).X (x i)) := by
  apply read_sample (f:=fun i y => (v i).donor ((u i).place (x i) y)
    (u i).a ((u i).cut (x i) y)) h.right
  intro J F z c y idy
  obtain ⟨a,b⟩ := h.get c _ y (idx.grow c) idy
  exact (h.pat.grow c).read_donor (c:=fun i => (u (z i)).place (x (z i)) (y i))
    (u:=fun i => (u (z i)).cut (x (z i)) (y i)) (a:=fun i => (u (z i)).a)
    (h.second.grow c) a b (h.address.grow c)

theorem Z (x : ∀ i, Fin (u i).left) (idx : Reads S (fun i => (x i).val)) :
    Reads S (fun i => (u i).Z (x i)) := by
  apply read_sample (f:=fun i y => (v i).T ((u i).place (x i) y)) h.right
  intro J F z c y idy
  exact (h.pat.grow c).read_T (c:=fun i => (u (z i)).place (x (z i)) (y i))
    (h.second.grow c) (h.get c _ y (idx.grow c) idy).1

theorem Y (y : ∀ i, Fin (u i).right) (idy : Reads S (fun i => (y i).val)) :
    Reads S (fun i => (u i).Y (y i)) := by
  apply read_sample (f:=fun i x => (v i).B ((u i).place x (y i)) ((u i).cut x (y i))) h.left
  intro J F z c x idx
  obtain ⟨a,b⟩ := h.get c x _ idx (idy.grow c)
  exact (h.pat.grow c).read_B (c:=fun i => (u (z i)).place (x i) (y (z i)))
    (u:=fun i => (u (z i)).cut (x i) (y (z i))) (h.second.grow c) a b

theorem shift (y : ∀ i, Fin (u i).right)
    (idy : Reads S (fun i => (y i).val)) :
    Reads S (fun i => (u i).shift (y i)) := by
  apply read_sample (f:=fun i x => (v i).maskMotion ((u i).place x (y i)) (u i).a.val) h.left
  intro J F z c x idx
  have loc := h.get c x (fun i => y (z i)) idx (idy.grow c)
  exact (h.pat.grow c).read_maskMotion (c:=fun i => (u (z i)).place (x i) (y (z i)))
    (h.second.grow c) loc.1 (h.address.grow c)

end Input
end MSSC.Edition2.Dense.Rectangle
