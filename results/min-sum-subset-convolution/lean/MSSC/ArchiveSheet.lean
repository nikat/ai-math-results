import MSSC.ArchiveBudget

/-! Each sheet chooses a split design for a single stage. Reserve
streams below a common pointer and the 13-word directory entries above it. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK PanelK.Design
open RingK FoldK FuseK ScoreK BundleK

variable {n s r w K N digit β k cap J H W T t₀ d cut floor x b dir e i : Nat}
    {L : Spec s r} {ps : List (Part n)} {ρ : Roles} {f g h : Table n}
    {A : MountK.Plan n} {G : Part n → Nat} {v : Mem}

structure Sheet (n i K w : Nat) (L : Spec s r) where
  m : Nat
  quota : Nat
  design : Design n m (m/K+1) w L
  p : Part n
  split : design.Split p i
  family : Series split quota
  z : Nat

namespace Sheet
variable (U : Sheet n i K w L)
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)

def patch (A : MountK.Plan n) (ps : List (Part n)) (J cap d x dir : Nat) : Patch :=
  let base := U.family.imageBase Z dir
  A.state ps i J (quotaFor ps J cap i) d x (U.family.allTasks Series.emptyPorts).length
    base (U.family.cells Z A.target U.z base)

def price (ps : List (Part n)) (β J cap t₀ : Nat) :=
  let E := min cap.log2 (bitWidth J cap*(i+1))
  let jobs := U.family.allTasks Series.emptyPorts
  let words := 2+(2*keyCount ps+13*ps.length+(U.family.streamSize Z+13*(1+jobs.length)))
  (jobs.map fun P => P.charge Z (24*J+1) n β E).sum + 23*(active ps).length +
    8*jobs.length+8*words+26+
    StageK.budget ps i (AxisK.digits n β (trialBits n β J)) t₀ (quotaFor ps J cap i)

def power (n β J cap i : Nat) :=
  (n+β+2)^(24*J+1)*2^(min cap.log2 (bitWidth J cap*(i+1)))


structure Fits (ps : List (Part n)) (β J cap H W floor dir b x e : Nat) : Prop where
  parts : U.family.parts = ps
  left : floor + U.family.streamSize Z ≤ dir
  right : dir + 13*(1+(U.family.allTasks Series.emptyPorts).length) ≤ b
  out : x ≤ U.z
  far : Addr H W (Series.limit U.design U.p i U.z)
  exponent : min cap.log2 (bitWidth J cap*(i+1)) ≤ n
  axis : n+(U.p.stage i).D.bits+AxisK.digits n β (trialBits n β J) ≤ (n+β+2)^e
  sx : origin x digit (power n β J cap i)+
    8*needed Z.plan w U.m (power n β J cap i) ≤ U.z
  powerFit : Data W ↑(U.m/K+1 : Nat)
  capL : Data W ↑(((L.R*2^L.t*L.xs.length)^K*2^w)^(U.m/K+1) : Nat)
  capR : Data W ↑((L.ys.length^K*2^w)^(U.m/K+1) : Nat)
  capC : Data W ↑(((L.R*L.zs.length)^K*2^w)^(U.m/K+1) : Nat)

end Sheet
end MSSC.RAM.Flow.ArchiveK
