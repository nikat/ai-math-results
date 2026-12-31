import MSSC.DocketSeries

/-! Discharge all batch-level static obligations for every suffix
of the schedule from a single stored description and uniform bounds. -/
namespace MSSC.RAM.Flow.PanelK.Design.Series
open Covering Covering.Bundle DonorK Kron LetterK MosaicK DocketK

variable {n m s r w i K J digit quota : Nat} {L : Spec s r} {p : Part n}
    {U : Design n m (m/K+1) w L} {S : U.Split p i}
    (Y : Series S quota)
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K J w digit)
    (dest : Part n → Nat) (z base : Nat)

open FuseK RingK FoldK

variable {H W x j β k q E e : Nat} {ρ : Roles} {f g h : Table n} {st : Mem} {R : Nat → Prop}

def location := DocketK.dir Z dest i base (Y.sections Z)

structure Ready (β q H W x j E e : Nat) (ρ : Roles) (R : Nat → Prop) (st : Mem) : Prop where
  filed : DocketK.Stored Z dest i z base (Y.sections Z) H W x R st
  same : Z.T = L.T
  hn : 0 < n
  hs : 2 ≤ s
  sx : origin x digit ((n+β+2)^j*2^E)+8*needed Z.plan w m ((n+β+2)^j*2^E) ≤ z
  he : E ≤ n
  input : n+(p.stage i).D.bits+AxisK.digits n β q ≤ (n+β+2)^e
  bits : (n+β+2)^groupWidthDegree (combined w (factors Z.plan)).widthConstant j digit e ≤ W
  roles : ∀ a ∈ Y.parts, a.plan.r = ρ
  whole : ∀ a ∈ Y.parts, a.plan.Whole a.field
  wide : ∀ a ∈ Y.parts, 2*n+2*(a.maps i).bits+7 ≤ W
  sep : 135*2^n ≤ base
  slots : ∀ a ∈ Y.parts, 135*2^n ≤ dest a ∧ dest a < base
  cap₁ : Data W ↑(((L.R*2^L.t*L.xs.length)^K*2^w)^(m/K+1) : Nat)
  cap₂ : Data W ↑((L.ys.length^K*2^w)^(m/K+1) : Nat)


variable {Y Z dest z base}

theorem Ready.batch (ready : Y.Ready Z dest z base β q H W x j E e ρ R st)
    (f g h : Table n) (k : Nat) (A rest)
    (suf : (A::rest) <:+ Y.plan Z dest z base) :
    A.Static Z β k f g h ρ q i H W x (Y.location Z dest base) (rest.length+1) j n E
      (n+(p.stage i).D.bits) e R st dest := by
  obtain ⟨P,mem,o,a,rfl,alo,rd⟩ := ready.filed.assigned suf
  rw [Y.merge,allTasks,List.mem_flatMap] at mem
  obtain ⟨B,_,hB⟩ := mem
  obtain ⟨pool,_,rfl⟩ := List.mem_map.mp hB
  let port := Family.movedPorts (U.withJ B) p i pool.val a o z
  have sep : 135*2^n ≤ port.startAt := Nat.le_trans ready.sep
    (Nat.le_trans alo (Nat.le_add_right ..))
  have slots (d : Part n) (hd : d ∈ Y.parts) :
      135*2^n ≤ dest d ∧ dest d < port.startAt := by
    obtain ⟨lo,hi⟩ := ready.slots d hd
    exact ⟨lo,Nat.lt_of_lt_of_le hi (Nat.le_trans alo (Nat.le_add_right ..))⟩
  exact (Y.family B).batch_ready pool.val pool.property port Z ready.same ready.hn ready.hs
    ready.sx ready.he ready.input ready.bits ready.roles ready.whole ready.wide sep slots
    ready.cap₁ ready.cap₂ (rd.left ready.cap₁) rd.right (rd.place β k f g h 1)

end MSSC.RAM.Flow.PanelK.Design.Series
