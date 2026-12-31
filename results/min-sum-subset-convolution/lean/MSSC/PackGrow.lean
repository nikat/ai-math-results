import MSSC.PackLimit
import MSSC.PackView

/-! Reserve output arrays above a read-only source. The proof that a
generator works on the source can be reused throughout the write loop. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I J : Type} {S : Scope I} {D : Scope J} {q : J → I} {v : I → Int}
    {T : I → Nat}

structure Extends (S : Scope I) (D : Scope J) (q : J → I) where
  var : S.Vars → D.Vars
  arg : ∀ x a, D.arg x (var a) = S.arg (q x) a
  size : ∀ x, D.n x = S.n (q x)
  high : ∀ x, S.h (q x) ≤ D.h x
  data : ∀ x j, j < S.h (q x) → D.data x j = S.data (q x) j

def View.extendsTo (e : View S D q) : Extends S D q :=
  ⟨e.var,e.arg,e.size,fun _ => Nat.le_of_eq (e.high _).symm,
    fun i j _ => congrFun (e.data i) j⟩

def Scope.grow (S : Scope I) (n : I → Nat) : Scope I := {S with h := n}

def Extends.self {n : I → Nat} (a : ∀ x, S.h x ≤ n x) :
    Extends S (S.grow n) id :=
  ⟨id,fun _ _ => rfl,fun _ => rfl,a,fun _ _ _ => rfl⟩

theorem Scan.grow (h : Scan S v T) (e : Extends S D q) :
    Scan D (fun y => v (q y)) (fun y => T (q y)) := by
  intro P
  let J' : Ports S := ⟨fun j => P.get (e.var j),P.r,fun _ => P.low _⟩
  obtain ⟨R,hR,run⟩ := h J'
  refine ⟨R,hR,?_⟩
  intro b hb
  obtain ⟨c,W,⟨d,hw⟩,ev⟩ := run b hb
  refine ⟨c,fun y => W (q y),⟨d,fun y => by rw [e.size]; exact hw _⟩,?_⟩
  intro y
  refine ⟨(ev (q y)).1,?_⟩
  intro m hm
  let src : Mem := fun j => if j < b then m j else S.data (q y) (j-b)
  have low : P.r < b := Nat.lt_of_lt_of_le hR hb
  have input : Source J' b (q y) src := by
    refine ⟨fun j => ?_,fun j => ?_⟩
    · rw [show src (J'.get j) = m (J'.get j) from
        ite_eq_left (Nat.lt_trans (J'.low j) low)]
      exact (hm.regs _).trans (e.arg y j)
    · simp [src,Nat.not_lt.mpr (Nat.le_add_right b j)]
  have eq : fence (b+S.h (q y)) m src = m := by
    funext j
    unfold fence src
    split
    · split
      · rfl
      next hj =>
        have dj := Nat.add_sub_of_le (Nat.le_of_not_lt hj)
        exact (e.data y (j-b) (by omega)).symm.trans
          ((hm.heap (j-b)).symm.trans (congrArg m dj))
    · rfl
  obtain ⟨t,l,cap,work,stay,output⟩ := (ev (q y)).2 src input
  have z := Fence.eval m work
  rw [eq] at z
  refine ⟨_,l,cap,z.mono (Nat.add_le_add_left (e.high _) _) (Nat.le_refl _),?_,?_⟩
  · intro j hj
    rw [fence,stay j hj]
    exact congrFun eq j
  · exact (ite_eq_left (show P.r < b+S.h (q y) by omega)).trans output

theorem Read.grow (h : Read S v) (e : Extends S D q) : Read D (fun y => v (q y)) :=
  (h.scan.grow e).read (.const _ _)

theorem Reads.grow {v : I → Nat} (h : Reads S v) (e : Extends S D q) :
    Reads D (fun y => v (q y)) := Read.grow (v:=fun x => v x) h e

end MSSC.Edition2
