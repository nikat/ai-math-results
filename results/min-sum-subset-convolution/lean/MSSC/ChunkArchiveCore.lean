import MSSC.ChunkArchiveCall
import MSSC.ChunkPrice

/-! The packet installation and the report correction have separate
budgets. The actual report allowance occurs only in the time bound. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK PanelK.Design
open RingK FoldK FuseK ScoreK BundleK ArchiveK

variable {n s r w K N digit J i : Nat} {L : Spec s r}

def price (U : Sheet n i K w L)
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (ps : List (Part n)) (β J cap t₀ : Nat) :=
  let E := min cap.log2 (bitWidth J cap*(i+1))
  let jobs := U.family.allTasks Series.emptyPorts
  let words := 2+(2*keyCount ps+13*ps.length+(U.family.streamSize Z+13*(1+jobs.length)))
  (jobs.map fun P => P.charge Z (24*J+1) n β E).sum + 23*(active ps).length +
    8*jobs.length+8*words+26+
    (budget ps i (AxisK.digits n β (trialBits n β J)) t₀ (quotaFor ps J cap i) + 70*ps.length)

variable (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (sheets : (i : Nat) → i < J → Sheet n i K w L)

def patches (A : MountK.Plan n) (ps : List (Part n)) (cap d x dir i : Nat) : Patch :=
  if hi : i < J then patch (sheets i hi) Z A ps J cap d x dir else []

def writes (A : MountK.Plan n) (ps : List (Part n)) (G : Part n → Nat)
    (β cap d b x dir : Nat) :=
  package A ps G J d b (denominator ps J cap) (J+1) (cap*(active ps).length) x dir β cap
    (patches Z sheets A ps cap d x dir)

def mounted (A : MountK.Plan n) (ps : List (Part n)) (G : Part n → Nat)
    (β cap d b x dir : Nat) (v : Mem) :=
  MountK.install v (writes Z sheets A ps G β cap d b x dir)

structure Ready (A : MountK.Plan n) (ps : List (Part n)) (β cap d floor dir b x e H W t₀ T : Nat) :
    Prop where
  same : Z.T = L.T
  hs : 2 ≤ s
  fits : ∀ i, ∀ hi : i < J, (sheets i hi).Fits Z ps β J cap H W floor dir b x e
  endAt : b+(file b (entries (patches Z sheets A ps cap d x dir) J)).length ≤ x-10
  width : ∀ p ∈ ps, ∀ i < J, 2*n+2*(p.maps i).bits+7 ≤ W
  bits : (n+β+2)^groupWidthDegree (combined w (Kron.factors Z.plan)).widthConstant
    (24*J+1) digit e ≤ W
  charge : ∀ i, ∀ hi : i < J, price (sheets i hi) Z ps β J cap t₀ ≤ T

end MSSC.RAM.Flow.ChunkK
