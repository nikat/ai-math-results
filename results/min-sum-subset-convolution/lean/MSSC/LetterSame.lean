import MSSC.LetterFrame
import MSSC.LetterShared

/-! Equal outer mask restrictions and shared input descriptions give
the same code. The output split is allowed to vary with the part. -/
namespace MSSC.RAM.Flow.LetterK.Frame
open Covering Covering.Bundle Kron MosaicK GridK

variable {n m s r d w : Nat}

private theorem code_resize {u v b : Nat} (D E : MapSpec n) (e : D.bits = E.bits)
    (F : Fin n → Bool) (J : Index n) (pool : List (Index n)) (ok : Index n → Bool)
    (outer : ∀ h ∈ pool, outerMask F h = h) (nd : pool.Nodup) (P : OrbitK.Pieces n F J)
    (g : Index n → Mask.Addr D.bits → Word u m)
    (g' : Index n → Mask.Addr E.bits → Word u m)
    (first : Index n → Word v m) (second : Index n → Word b m)
    (loc : Fin d → Fin w → Option (Fin n))
    (off : ∀ i k j, loc i k = some j → F j = false)
    (labels : ∀ B a, g B a = g' B (cast (congrArg Mask.Addr e) a))
    (same : ∀ a j, F j = true → D.D a j = E.D (cast (congrArg Mask.Addr e) a) j) :
    (OrbitK.code F D J pool ok outer nd P g first second loc off).resize e =
      OrbitK.code F E J pool ok outer nd P g' first second loc off := by
  rcases D with ⟨t,A,la,va⟩
  rcases E with ⟨t',B,lb,vb⟩
  change t = t' at e
  subst t'
  have eq : g = g' := funext fun x => funext (labels x)
  subst g'
  exact OrbitK.code_congr F same J la lb va vb pool ok outer nd P g first second loc off

variable {L : Spec s r} {p p' : Part n} {i : Nat}
    (A : Frame L p i m d w) (B : Frame L p' i m d w)
    (e : (p.stage i).D.bits = (p'.stage i).D.bits)

theorem input_same (field : A.F = B.F) (jbits : A.J = B.J) (pool : A.pool = B.pool)
    (ok : A.ok = B.ok) (pieces : HEq A.P B.P) (slot : A.slot = B.slot) (loc : A.loc = B.loc)
    (extract : ∀ a, A.extract a = B.extract (cast (congrArg Mask.Addr e) a))
    (same : ∀ a j, A.F j = true →
      (p.stage i).D.D a j = (p'.stage i).D.D (cast (congrArg Mask.Addr e) a) j) :
    A.input.resize e = B.input := by
  rcases A with ⟨F,J,poolA,hp,okA,P,s,locA,off,x,split⟩
  rcases B with ⟨F',J',poolB,hp',okB,P',s',locB,off',x',split'⟩
  simp only at field jbits pool ok pieces slot loc extract same
  subst F' J' poolB okB s' locB
  have eq := eq_of_heq pieces
  subst P'
  unfold input OrbitK.batchCode
  apply code_resize (p.stage i).D (p'.stage i).D e
  · intro y a
    funext j
    simp only [label,extract a]
  · exact same

theorem query_resize {a b : Nat} {l : Join.Label n} {z : Word (L.R*L.zs.length) m}
    (eq : A.input.resize e = B.input) (slot : A.slot = B.slot)
    (q : Query B.input L.T B.slot a b p' i l z) :
    Query A.input L.T A.slot a b p' i l z := by
  rw [slot]
  obtain ⟨e',h⟩ := q
  refine ⟨e,?_⟩
  rw [eq]
  exact h

end MSSC.RAM.Flow.LetterK.Frame
