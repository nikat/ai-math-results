import MSSC.PackFour

/-! A joint metric can be compiled from four separately computable
metrics. Their totals are computed before comparing columns. -/
namespace MSSC.Edition2.Binary
open Mask

variable {I : Type} {S : Scope I} {w t : I → Nat}
    {a b c d : (x : I) → Metric (w x)}

structure Available (S : Scope I) (w : I → Nat) (a : (x : I) → Metric (w x)) : Prop where
  feed : Feed S w (fun x => (a x).f)
  total : Read S (fun x => (a x).total)

theorem Available.other (A : Available S w a) (B : Available S w b) (C : Available S w c) :
    Read S (fun x => Metric.other (a x) (b x) (c x)) :=
  (A.total.mul B.total).mul C.total

theorem Available.joint (A : Available S w a) (B : Available S w b)
    (C : Available S w c) (D : Available S w d) :
    Feed S w (fun x => Metric.joint (a x) (b x) (c x) (d x)) := by
  intro J E p ctx v idx inside
  have u := (A.feed ctx v idx inside).mul ((B.other C D).view ctx)
  have y := (B.feed ctx v idx inside).mul ((C.other D A).view ctx)
  have z := (C.feed ctx v idx inside).mul ((D.other A B).view ctx)
  have r := (D.feed ctx v idx inside).mul ((A.other B C).view ctx)
  exact ((u.add y).add z).add r

def Weights.metric (w : Nat) (a : Weights) (pos : 0 < a.off+a.on) : Metric w :=
  ⟨a.score,a.nonneg,a.pos w pos⟩

theorem Available.weights (width : Reads S w) (W : Poly S.n w)
    {u : I → Weights} (off : Reads S (fun x => (u x).off))
    (on : Reads S (fun x => (u x).on)) (pos : ∀ x, 0 < (u x).off+(u x).on) :
    Available S w (fun x => Weights.metric (w x) (u x) (pos x)) := by
  refine ⟨compile_weights width W off on,?_⟩
  exact ((Read.add off on).power width W).congr fun _ => (Weights.total ..).symm

def word4 {w : Nat} (a b c d : Metric w) :=
  matrix (Metric.joint a b c d)

def image {w t : Nat} (u : Nat) (z : Addr t) :=
  unravel w (act w u (RAM.Flow.Butterfly.offset z) t)

theorem four_guarantee {w t : Nat} (a b c d : Metric w) :
    let A := image (w:=w) (t:=t) (word4 a b c d t)
    Metric.Good a A ∧ Metric.Good b A ∧ Metric.Good c A ∧ Metric.Good d A := by
  have eq : image (w:=w) (t:=t) (word4 a b c d t) =
      map (Metric.joint a b c d) t := by
    funext z
    rw [image,word4,act_full,unravel_offset]
  dsimp only
  rw [eq]
  exact Metric.all ..

theorem four_generate (width : Reads S w) (count : Reads S t)
    (W : Poly S.n w) (T : Poly S.n t)
    (A : Available S w a) (B : Available S w b) (C : Available S w c) (D : Available S w d) :
    Scan S (fun x => ↑(word4 (a x) (b x) (c x) (d x) (t x))) (fun x => 2^(t x+w x)) :=
  generate width count W T (A.joint B C D)

end MSSC.Edition2.Binary
