import MSSC.MountTape

/-! Install the input directory and the zero packets for a whole
panel. The post-installation memory is determined by the inputs. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle ScoreK BundleK SweepK CollectK

variable {n β k q i B j J I H W d x a b z count base : Nat} {f g h : Table n}
    {R S U : Nat → Prop} {v t : Mem} {p : Part n} {ps : List (Part n)}
    {xs : List Nat} {A : Plan n}

open RingK FoldK FuseK LetterK PanelK PanelK.Design

variable {m s r w K N digit quota : Nat} {L : Spec s r}
    {D : Design n m (m/K+1) w L} {C : D.Split p i} {F : Series C quota}
    {Z : MosaicK.Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length)
      s r K N w digit}

structure Stage (A : Plan n) (F : Series C quota)
    (Z : MosaicK.Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length)
      s r K N w digit)
    (ps : List (Part n)) (β k q j J B H W d x a b z base degree E e : Nat)
    (f g h : Table n) (ρ : Roles) (R : Nat → Prop) (v : Mem) : Prop where
  eq : F.parts = ps
  same : Z.T = L.T
  hs : 2 ≤ s
  fit : F.Bounds Z A.target z base H W x
  sources : A.Setup ps i J B base β k q j H W d f g h R v
  tape : A.Tape ps i J B d x (F.allTasks Series.emptyPorts).length base a b j H W
    (F.cells Z A.target z base) R v
  quiet : ∀ l, fixed R l → zone (x-9) l
  axes : ∀ l, axisKept n l → fixed R l
  inputs : AxisK.Prepared β k q f g h ρ v
  keep : fixed R (x-10)
  ptr : v (x-10) = F.location Z A.target base
  sx : origin x digit ((n+β+2)^degree*2^E) +
    8*needed Z.plan w m ((n+β+2)^degree*2^E) ≤ z
  he : E ≤ n
  input : n+(p.stage i).D.bits+AxisK.digits n β q ≤ (n+β+2)^e
  bits : (n+β+2)^groupWidthDegree (combined w (Kron.factors Z.plan)).widthConstant degree digit e ≤ W
  roles : ∀ q ∈ ps, q.plan.r = ρ
  whole : ∀ q ∈ ps, q.plan.Whole q.field
  lo : ∀ q ∈ ps, 135*2^n ≤ A.target q

variable {degree E e : Nat} {ρ : Roles}
    (stage : A.Stage F Z ps β k q j J B H W d x a b z base degree E e f g h ρ R v)

local notation "data" => F.cells Z A.target z base

include stage

theorem Stage.stored :
    SweepK.Stored H W d j a b R v (A.state ps i J B d x (F.allTasks Series.emptyPorts).length base data) :=
  stage.sources.image stage.tape stage.fit.words (by rw [←stage.eq]; exact stage.fit.width)

theorem Stage.ready :
    F.Ready Z A.target z base β q H W x degree E e ρ
      (A.region ps i J B d x (F.allTasks Series.emptyPorts).length base data R) (A.updated ps i J B d x (F.allTasks Series.emptyPorts).length base data v) := by
  refine ⟨stage.sources.directory_image stage.fit stage.stored stage.axes stage.keep stage.ptr,
    stage.same,stage.sources.positive,stage.hs,stage.sx,stage.he,stage.input,stage.bits,?_,?_,
    stage.fit.width,stage.fit.sep,?_,stage.fit.capL,stage.fit.capR⟩
  · rw [stage.eq]; exact stage.roles
  · rw [stage.eq]; exact stage.whole
  · intro q hq
    exact ⟨stage.lo q (stage.eq ▸ hq),stage.fit.slots q hq⟩

theorem Stage.layout :
    SweepK.Layout ps β k f g h q i B j J H W d x (x-9) a b R v
      (A.state ps i J B d x (F.allTasks Series.emptyPorts).length base data)
      (A.live ps i J B d x (F.allTasks Series.emptyPorts).length base data R) (A.stable ps i J B R)
      (A.updated ps i J B d x (F.allTasks Series.emptyPorts).length base data v) A.root A.pt A.work A.keys (F.allTasks Series.emptyPorts).length := by
  have bound := stage.tape.high
  have low := stage.tape.endAt
  exact stage.sources.layout stage.stored (by omega) (by omega) stage.quiet
    stage.tape.len stage.tape.last

end MSSC.RAM.Flow.MountK.Plan
