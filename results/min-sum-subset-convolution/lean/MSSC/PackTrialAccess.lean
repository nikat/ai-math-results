import MSSC.PackTrialTotal

/-! Compile the three numerical feeds and the position labels.
A label book is a single polynomial-bit integer, or any equally
readable representation of the individual tags. -/
namespace MSSC.Edition2.Dense.Trial
open Block Parcel Contraction FloorFilter FloorFilter.Packed

variable {I U : Type} {S : Scope I} {D : Scope U} {q : U → I}
    {n cells : I → Nat} {t : I → Trial}

structure Input (S : Scope I) (n cells : I → Nat) (t : I → Trial) : Prop where
  size : Reads S n
  cap : Poly S.n n
  X : Parcel.Source S n (fun i => (t i).X)
  Y : Parcel.Source S n (fun i => (t i).Y)
  Z : Parcel.Source S n (fun i => (t i).Z)
  gate : Read (S.pick cells) (fun i => (t i.1).gate i.2.val)
  cs : Packed.Input S (fun i => (t i).cs)
  tags : Reads (S.pick n) (fun i => (t i.1).g i.2.val)

namespace Input
variable (h : Input S n cells t)
include h

theorem grow (ctx : Extends S D q) :
    Input D (fun i => n (q i)) (fun i => cells (q i)) (fun i => t (q i)) := by
  have bits := (Reads.const _ 2).power h.size h.cap
  have cur (k : I → Nat) : Nonempty (Extends (S.pick k) (D.pick (fun i => k (q i)))
      (fun i => ⟨q i.1,i.2⟩)) :=
    ⟨⟨Option.map ctx.var,by intro i t;cases t with
      | none => rfl
      | some t => exact ctx.arg _ _,fun _ => ctx.size _,fun i => ctx.high i.1,
      fun i j hi => ctx.data i.1 j hi⟩⟩
  obtain ⟨a⟩ := cur n
  obtain ⟨b⟩ := cur cells
  exact ⟨h.size.grow ctx,h.cap.grow ctx,
    Parcel.Source.grow (X:=fun i => (t i).X) h.X ctx bits,
    Parcel.Source.grow (X:=fun i => (t i).Y) h.Y ctx bits,
    Parcel.Source.grow (X:=fun i => (t i).Z) h.Z ctx bits,h.gate.grow b,
    ⟨h.cs.widths.grow ctx,h.cs.moduli.grow ctx,h.cs.factors.grow ctx,h.cs.short.grow ctx,
     fun i => (t (q i)).good⟩,h.tags.grow a⟩

theorem label {x : I → Nat} (idx : Reads S x) :
    Reads S (fun i => Tags.label (n i) (x i) (t i).g) := by
  have ctx := View.pick S n
  have k : Poly (S.pick n).n (fun i => i.2.val) :=
    (h.cap.view ctx).le fun i => Nat.le_of_lt i.2.isLt
  exact h.size.sum (f:=fun i j => Tags.bit (x i) j * (t i).g j)
    h.cap (((idx.view ctx).bit h.size.index k).mul h.tags)

theorem leg {f : I → Feed} {extra : I → Nat} (src : Parcel.Source S n f)
    (bias : Reads S extra) : Parcel.Source S n (fun i => (t i).leg (n i) (f i) (extra i)) := by
  intro U D q ctx j r small
  obtain ⟨z,v⟩ := src ctx r small
  have first := (h.cs.view ctx).word_read z
  exact ⟨(first.add (bias.view ctx)).add ((h.grow ctx.extendsTo).label r),v⟩

theorem first : Parcel.Source S n (fun i => (t i).first (n i)) :=
  h.leg (f:=fun i => (t i).X) h.X h.cs.bias_read

theorem second : Parcel.Source S n (fun i => (t i).second (n i)) :=
  h.leg (f:=fun i => (t i).Y) h.Y (.const _ 0)

theorem back : Back.Input S n cells (fun i => (t i).back (n i)) :=
  let u := (Reads.const S 4).power h.cs.length h.cs.size
  ⟨h.leg (f:=fun i => (t i).Z) h.Z (.const _ 0),u,h.gate,
    (h.cs.view (View.pick S _)).offset_read u.index⟩

end Input
end MSSC.Edition2.Dense.Trial
