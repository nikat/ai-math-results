import MSSC.PackRectangleMatch

/-! Physical mask weights and modular keys for a numerical search.
The reserved key still fits in one extra bit. -/
namespace MSSC.Edition2.Dense.Rectangle.Input
open Block Contraction Kron FloorFilter FloorFilter.Packed

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {v : I → Pattern p} {u : ∀ i, Rectangle (v i)} {t : I → Trial} {e b : I → Nat}
    (h : Input S u) (g : Trial.Input S (fun i => (v i).n) (fun i => (v i).cellCount) t)

include h g

theorem query (P : Reads S e) (E : Poly S.n e)
    (x : ∀ i, Fin (u i).left) (k : ∀ i, Fin (4^(t i).cs.length))
    (idx : Reads S (fun i => (x i).val)) (key : Reads S (fun i => (k i).val)) :
    Reads S (fun i => (u i).query (t i) (e i) (x i) (k i)) := by
  have a := g.first (View.pre S id) (h.X x idx) (fun _ => X_lt ..)
  have z := g.back.feed (View.pre S id) (h.Z x idx) (fun _ => Z_lt ..)
  have q := (Reads.const S 2).power P E
  exact (((z.1.add (g.cs.offset_read key)).sub a.1).mod q).toNat

theorem value (P : Reads S e) (E : Poly S.n e)
    (y : ∀ i, Fin (u i).right) (idy : Reads S (fun i => (y i).val)) :
    Reads S (fun i => (u i).value (t i) (e i) (y i)) := by
  have a := g.second (View.pre S id) (h.Y y idy) (fun _ => Y_lt ..)
  exact (a.1.mod ((Reads.const S 2).power P E)).toNat

theorem stored (emit : Bool) (P : Reads S e) (E : Poly S.n e) (B : Reads S b)
    (y : ∀ i, Fin (u i).right) (idy : Reads S (fun i => (y i).val)) :
    Reads S (fun i => (u i).stored (t i) emit (e i) (b i) (y i)) := by
  have a := h.shift y idy
  have q := (Reads.const S 2).power P E
  have v' := h.value g P E y idy
  have pivot := Gauss.read_log h.pat.n h.pat.N a (fun i => (u i).shift_lt _)
  cases emit
  · apply (a.ite_eq (.const _ 0) q (pivot.ite_eq B v' q)).congr
    intro i
    unfold Rectangle.stored selected
    split <;> simp_all only [Bool.false_eq_true,false_or,not_true_eq_false,false_and,↓reduceIte,
      ne_eq,not_false_eq_true,true_and]
  · apply (a.ite_eq (.const _ 0) q v').congr
    intro i
    unfold Rectangle.stored selected
    split <;> simp_all only [true_or,not_true_eq_false,↓reduceIte,ne_eq,not_false_eq_true,and_true]

theorem item (o : Output) (l : Leg)
    (x : ∀ i, Fin (u i).left) (y : ∀ i, Fin (u i).right)
    (idx : Reads S (fun i => (x i).val)) (idy : Reads S (fun i => (y i).val)) :
    Reads S (fun i => Trial.label (v i) o l ((u i).place (x i) (y i)) (u i).a
      ((u i).cut (x i) (y i))) ∧
    Read S (fun i => -(t i).weight (v i) ((u i).place (x i) (y i)) (u i).a
      ((u i).cut (x i) (y i))) := by
  let c := fun i => (u i).place (x i) (y i)
  have a := h.X x idx
  have d := h.Y y idy
  have z := h.Z x idx
  have loc := (h.get (View.pre S id).extendsTo x y idx idy).1
  have gate := g.gate.useCursor (q:=id) (j:=c) (View.pre S id).extendsTo loc
  constructor
  · cases l
    · exact a.congr fun i => ((u i).at_row (x i) (y i)).1
    · exact d.congr fun i => ((u i).at_col (x i) (y i)).1
    · cases o
      · exact loc
      · exact z.congr fun i => ((u i).at_row (x i) (y i)).2
  · have X := (g.X (View.pre S id) a (fun _ => X_lt ..)).2
    have Y := (g.Y (View.pre S id) d (fun _ => Y_lt ..)).2
    have Z := (g.Z (View.pre S id) z (fun _ => Z_lt ..)).2
    apply (((Z.mul gate).mul (X.mul Y)).neg).congr
    intro i
    rw [((u i).at_row (x i) (y i)).1,((u i).at_row (x i) (y i)).2,((u i).at_col (x i) (y i)).1]
    rfl

end MSSC.Edition2.Dense.Rectangle.Input
