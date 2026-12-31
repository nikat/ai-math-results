import MSSC.ChooseDescriptionsFixed
import MSSC.ChooseProduce

/-! A direct interface from quota layers to the two label tapes.
The right-hand enable bit can be computed from the key and the
requested slice weights alone. -/
namespace MSSC.Covering.Quota
open RAM.Flow.QuotaK

variable {n : Nat} {ps : List (Part n)} {ts js : List (Index n)}
  (m : MapSpec n) (a : Mask.Addr m.bits) (g : Index n)

def leftDesc (ps : List (Part n)) (enabled : Bool) : Desc n :=
  ⟨leftA m a g,leftB m a g,leftLayer m a g ps enabled⟩

def rightDesc (ps : List (Part n)) (enabled : Bool) : Desc n :=
  ⟨rightA m a g,rightB m a g,rightLayer m a g ps enabled⟩

theorem leftDesc_good (enabled : Bool) (nd : (coordinates ps).Nodup)
    (bound : ∀ p ∈ ps, p.quota ≤ n+1) : (leftDesc m a g ps enabled).Good true :=
  ⟨leftLayer_nodup m a g enabled nd,leftLayer_clear m a g ps enabled,
    layerParts_need _ _ _ bound⟩

theorem rightDesc_good (enabled : Bool) (nd : (coordinates ps).Nodup)
    (bound : ∀ p ∈ ps, p.quota ≤ n+1) : (rightDesc m a g ps enabled).Good false :=
  ⟨rightLayer_nodup m a g enabled nd,rightLayer_clear m a g ps enabled,
    layerParts_need _ _ _ bound⟩

theorem leftDesc_length (ps : List (Part n)) (enabled : Bool) :
    (leftDesc m a g ps enabled).parts.length ≤ ps.length+1 :=
  layerParts_length _ _ _ _

theorem rightDesc_length (ps : List (Part n)) (enabled : Bool) :
    (rightDesc m a g ps enabled).parts.length ≤ ps.length+1 :=
  layerParts_length _ _ _ _

theorem leftDesc_pieces (ps : List (Part n)) (enabled : Bool) :
    (leftDesc m a g ps enabled).pieces.length ≤ ps.length+1 := by
  rw [Desc.pieces,List.length_map]
  exact leftDesc_length _ _ _ _ _

theorem rightDesc_pieces (ps : List (Part n)) (enabled : Bool) :
    (rightDesc m a g ps enabled).pieces.length ≤ ps.length+1 := by
  rw [Desc.pieces,List.length_map]
  exact rightDesc_length _ _ _ _ _

theorem leftDesc_span (enabled : Bool) (nd : (coordinates ps).Nodup) :
    (leftDesc m a g ps enabled).span ≤ 3*(ps.length+1)+n :=
  layerParts_cells _ _ _ nd

theorem rightDesc_span (enabled : Bool) (nd : (coordinates ps).Nodup) :
    (rightDesc m a g ps enabled).span ≤ 3*(ps.length+1)+n :=
  layerParts_cells _ _ _ nd

theorem leftDesc_perm (enabled : Bool) (nd : (coordinates ps).Nodup) (ht : ts.Nodup)
    (cover : ∀ i, leftFree m a g i = true → i ∈ coordinates ps)
    (layer : ∀ T, T ∈ ts ↔ Layer ps T)
    (uniform : ∀ x, Supported (leftFree m a g) x →
      (moveLabel true (leftA m a g) (leftB m a g) x).2 ∈ ts →
      (m.valid (moveLabel true (leftA m a g) (leftB m a g) x).1 = true ↔ enabled = true)) :
    ((leftDesc m a g ps enabled).list true).Perm (Join.leftGroup m a ts g.val) :=
  leftLayer_perm m a g enabled nd ht cover layer uniform

theorem rightDesc_perm (enabled : Bool) (nd : (coordinates ps).Nodup) (hj : js.Nodup)
    (cover : ∀ i, rightFree m a g i = true → i ∈ coordinates ps)
    (layer : ∀ J, J ∈ js ↔ Layer ps J)
    (uniform : ∀ x, Supported (rightFree m a g) x → rightMask m a g x ∈ js →
      (¬m.fixed (rightMask m a g x) a ↔ enabled = true)) :
    ((rightDesc m a g ps enabled).list false).Perm (Join.rightGroup m a js g.val) :=
  rightLayer_perm m a g enabled nd hj cover layer uniform

/-- No uniformity hypothesis on fixedness is needed on the right. -/
theorem rightDesc_exact (nd : (coordinates ps).Nodup) (hj : js.Nodup)
    (cover : ∀ i, rightFree m a g i = true → i ∈ coordinates ps)
    (layer : ∀ J, J ∈ js ↔ Layer ps J) :
    ((rightDesc m a g ps (rightEnabled m a g ps)).list false).Perm
      (Join.rightGroup m a js g.val) :=
  rightDesc_perm m a g _ nd hj cover layer (right_uniform m a g cover layer)

end MSSC.Covering.Quota
