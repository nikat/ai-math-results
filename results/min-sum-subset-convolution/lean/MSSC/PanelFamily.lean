import MSSC.PanelQuery
import MSSC.PanelCommon

/-! A group reads a single pair of input lists for all the selected
splits. The requested output word varies with the split. -/
namespace MSSC.RAM.Flow.PanelK
open Covering Covering.Bundle DonorK GridK MosaicK LetterK Kron

variable {n m s r d w i : Nat} {L : Spec s r} {p : Part n}

namespace Design

variable {U : Design n m d w L} (S : U.Split p i)
    (g : List (Index n)) (hg : g ∈ U.groups p i)

structure Family (S : U.Split p i) where
  parts : List (Part n)
  xs : Part n → List (Join.Label n)
  pick : Part n → Fin m → Fin r
  sub : ∀ q ∈ parts, xs q ⊆ q.keys
  agrees : ∀ q ∈ parts, ∀ l ∈ xs q, U.Agrees l
  shared : ∀ q ∈ parts, ∃ V : U.Split q i, Common S V ∧ V.split = pick q

namespace Family

variable {S} (Y : Family S)

def labels := batchLabels U.F U.J i Y.xs g

def word (q : Part n) (l : Join.Label n) :=
  let D := (q.stage i).D
  let γ := OrbitK.shiftFor U.F D U.J l
  L.request D U.slot (Y.pick q) l γ (L.digit m g (base U.F D γ l))

theorem cover :
    ((U.groups p i).flatMap fun pool => Y.parts.flatMap fun q =>
      (Y.labels pool q).map (Prod.mk q)).Perm
        (Y.parts.flatMap fun q => (Y.xs q).map (Prod.mk q)) :=
  batches_perm U.F U.J i L.R m _ Y.parts Y.xs
    (fun q hq => by obtain ⟨_,same,_⟩ := Y.shared q hq; exact same.groups.symm) Y.agrees

theorem subset (q : Part n) (hq : q ∈ Y.parts) : Y.labels g q ⊆ q.keys :=
  fun _ h => Y.sub q hq (List.mem_filter.mp h).1

theorem read (q : Part n) (hq : q ∈ Y.parts) (l : Join.Label n) (hl : l ∈ Y.labels g q) :
    Query (S.frame g hg).input L.T U.slot U.A U.B q i l (Y.word g q l) := by
  obtain ⟨V,same,e⟩ := Y.shared q hq
  have hg' := same.groups ▸ hg
  have key : (V.frame g hg').key l ∈ g := of_decide_eq_true (List.mem_filter.mp hl).2
  have query := V.query g hg' l (Y.sub q hq (List.mem_filter.mp hl).1)
    (Y.agrees q hq l (List.mem_filter.mp hl).1) key
  have out : Y.word g q l = (V.frame g hg').output l := by
    unfold word
    rw [←e]
    rfl
  rw [out]
  exact (S.frame g hg).query_resize (V.frame g hg') same.bits (same.input _ hg hg') rfl query

end Family
end Design
end MSSC.RAM.Flow.PanelK
