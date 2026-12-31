import MSSC.PanelDesign

/-! Splits that share the outer mask and local address extraction have
identical input tables for each common group. -/
namespace MSSC.RAM.Flow.PanelK.Design
open Covering Covering.Bundle LetterK

variable {n m d w s r i : Nat} {L : Spec s r} {p q : Part n}
    {U : Design n m d w L}

structure Common (S : U.Split p i) (V : U.Split q i) : Prop where
  bits : (p.stage i).D.bits = (q.stage i).D.bits
  extract : ∀ a, S.extract a = V.extract (cast (congrArg Mask.Addr bits) a)
  same : ∀ a j, U.F j = true →
    (p.stage i).D.D a j = (q.stage i).D.D (cast (congrArg Mask.Addr bits) a) j

private theorem groups_equal (U : Design n m d w L) (D E : MapSpec n) (e : D.bits = E.bits)
    (same : ∀ a j, U.F j = true → D.D a j = E.D (cast (congrArg Mask.Addr e) a) j) :
    OrbitK.groups U.F D U.J L.R m = OrbitK.groups U.F E U.J L.R m := by
  rcases D with ⟨t,A,la,va⟩
  rcases E with ⟨t',B,lb,vb⟩
  change t = t' at e
  subst t'
  exact OrbitK.groups_congr U.F same U.J la lb va vb L.R m

variable {S : U.Split p i} {V : U.Split q i}

theorem Common.groups (h : Common S V) : U.groups p i = U.groups q i :=
  groups_equal U _ _ h.bits h.same

theorem Common.input (h : Common S V) (g : List (Index n))
    (hg : g ∈ U.groups p i) (hg' : g ∈ U.groups q i) :
    (S.frame g hg).input.resize h.bits = (V.frame g hg').input :=
  (S.frame g hg).input_same (V.frame g hg') h.bits rfl rfl rfl rfl HEq.rfl rfl rfl
    h.extract h.same

end MSSC.RAM.Flow.PanelK.Design
