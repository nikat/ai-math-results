import MSSC.PanelSeries
import MSSC.PanelSize
import MSSC.PanelCharge

/-! Once the plan, word bounds and physical tapes are in place,
the structural correctness obligations of a batch follow from the
layout, slice and mask data. -/
namespace MSSC.RAM.Flow.PanelK
open Covering Covering.Bundle DonorK GridK MosaicK LetterK Kron

variable {n m s r d w i : Nat} {L : Spec s r} {p : Part n}

namespace Design

variable {K J digit : Nat} {U : Design n m (m/K+1) w L} {S : U.Split p i}

namespace Family
variable (Y : Family S) (g : List (Index n)) (hg : g ∈ U.groups p i)
    (ports : Ports)

open FuseK RingK FoldK CollectK

variable (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K J w digit)
    {β k q H W x dir rem j E e : Nat} {f h v : Table n} {ρ : Roles}
    {R : Nat → Prop} {st : Mem} {dest : Part n → Nat}

local notation "P" => Y.batch g hg ports

theorem batch_ready (same : Z.T = L.T) (hn : 0 < n) (hs : 2 ≤ s)
    (sx : origin x digit ((n+β+2)^j*2^E)+8*needed Z.plan w m ((n+β+2)^j*2^E) ≤ ports.z₁)
    (he : E ≤ n)
    (input : n+(p.stage i).D.bits+AxisK.digits n β q ≤ (n+β+2)^e)
    (bits : (n+β+2)^groupWidthDegree (combined w (factors Z.plan)).widthConstant j digit e ≤ W)
    (roles : ∀ a ∈ Y.parts, a.plan.r = ρ)
    (whole : ∀ a ∈ Y.parts, a.plan.Whole a.field)
    (wide : ∀ a ∈ Y.parts, 2*n+2*(a.maps i).bits+7 ≤ W)
    (sep : 135*2^n ≤ ports.startAt)
    (slots : ∀ a ∈ Y.parts, 135*2^n ≤ dest a ∧ dest a < ports.startAt)
    (cap₁ : Data W ↑(((L.R*2^L.t*L.xs.length)^K*2^w)^(m/K+1) : Nat))
    (cap₂ : Data W ↑((L.ys.length^K*2^w)^(m/K+1) : Nat))
    (left : Tables (P).C.parts.heads (P).C.parts.tails ((P).C.leftOffsets Z.hk Z.a₀)
      ((P).C.tailOffsets Z.hk Z.a₀) H W x ports.a₁ ports.b₁ ports.z₁ st)
    (right : Tables [()] (P).C.parts.right (fun _ => (0,133*2^n))
      (rightOffsets Z.hk Z.b₀ (P).C.second (P).C.loc) H W x ports.a₂ ports.b₂ ports.z₂ st)
    (place : Place H W x dir rem ports.startAt (m/K+1) R st ((P).G Z st) ((P).F Z st)
      ((P).jobs Z dest β k f v h i 1)) :
    (P).Static Z β k f v h ρ q i H W x dir rem j n E (n+(p.stage i).D.bits) e R st dest := by
  refine ⟨sx,U.small hn hs,he,input,bits,roles,whole,wide,sep,slots,Y.subset g,?_,?_,?_,
    cap₁,cap₂,S.left_length g hg,S.right_length g hg,left,right,place⟩
  · rw [same]
    exact Y.read g hg
  · intro a ha
    exact ((inner_mem U.F U.slot U.loc U.A L.x U.layout a).mp ha).2.1
  · intro a ha
    exact ((rightList_exact U.F U.J U.slot U.loc U.B L.y U.layout a).mp ha).2.1

end Family
end Design
end MSSC.RAM.Flow.PanelK
