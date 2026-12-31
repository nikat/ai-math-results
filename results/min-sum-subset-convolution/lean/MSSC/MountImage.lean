import MSSC.MountRegion

/-! The four kinds of addresses read by the tensor loop are all
provided by the protected memory and the initialization tape. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle ScoreK BundleK SweepK CollectK

variable {n β k q i B j J I H W d x a b z count base : Nat} {f g h : Table n}
    {R S U : Nat → Prop} {v t : Mem} {p : Part n} {ps : List (Part n)}
    {xs : List Nat} {A : Plan n}

open LetterK PanelK PanelK.Design

variable {m s r w K N digit quota : Nat} {L : Spec s r}
    {D : Design n m (m/K+1) w L} {C : D.Split p i} {F : Series C quota}
    {Z : MosaicK.Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length)
      s r K N w digit}

def target (A : Plan n) := slotOf A.pt A.keys

variable (s₀ : A.Setup ps i J B base β k q j H W d f g h R v)
    (fit : F.Bounds Z A.target z base H W x)
    (stored : Stored H W d j a b R v
      (A.state ps i J B d x count base (F.cells Z A.target z base)))
    (axes : ∀ l, axisKept n l → fixed R l)
    (keep : fixed R (x-10)) (atPtr : v (x-10) = F.location Z A.target base)

include s₀ fit stored axes keep atPtr

theorem Setup.directory_image :
    let ys := F.cells Z A.target z base
    DocketK.Stored Z A.target i z base (F.sections Z) H W x
      (A.region ps i J B d x count base ys R) (A.updated ps i J B d x count base ys v) := by
  have lo := fit.sep
  have hi := fit.room
  have := Nat.two_pow_pos n
  refine ⟨F.sections_common Z,by omega,fit.out,?_,?_,by omega,hi,
    (s₀.anchor stored _ keep.1).trans atPtr,
    A.image_tape ps i J B d x count base _ v stored.nd,?_⟩
  · rw [F.merge]; exact F.far fit.far
  · intro P hP; rw [(F.uniform Z hP).2]; exact fit.power
  · intro l hl
    rcases hl with ptr | inside | rest
    · subst l; exact s₀.preserve stored _ keep
    · exact s₀.loaded stored l inside.1 inside.2
    · exact s₀.preserve stored l (axes l (by unfold axisKept; omega))

end MSSC.RAM.Flow.MountK.Plan
