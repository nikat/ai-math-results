import DualColoring.Field
import DualColoring.Rebase
import DualColoring.Slots
import DualColoring.Tower

/-!
# Constructing Setup for every reduced graph

The remaining target is the rank. Earlier neighbors are completed to a list
of t vertices for interpolation, but only the neighbor coordinates are active.
-/
namespace DualColoring
open Lean.Grind Square Projection Local

variable {F R : Type} [Field F] [CommSemiring R] {G : Graph}
  {v N t : Nat} {M : Model F R}

namespace Slots
variable (J : Slots G v N t) (a : Nat → F)

omit [Field F] in
theorem distinct_labels (inj : ∀ i, i < N → ∀ j, j < N → a i = a j → i = j) :
    (J.points.map a).Nodup := by
  apply List.pairwise_map.mpr
  apply J.nodup.imp_of_mem
  intro i j hi hj ne h
  exact ne (inj i (J.bound i hi) j (J.bound j hj) h)

def localBasis (ct : ∀ u : F, u + u = 0) (A : Free M) (rank : M.e.length = t)
    (inj : ∀ i, i < N → ∀ j, j < N → a i = a j → i = j) :
    Basis A.presentation G.choices (M.label a) v := by
  let us := J.points.map a
  have len : M.e.length = us.length := by simp [us, J.length, rank]
  have hd := J.distinct_labels a inj
  refine {
    active := J.active
    distinct := J.distinct
    leaf := fun i => J.points[i]?.getD 0
    slot := J.slot
    below := J.below
    covers := J.covers
    forward := (A.forward len).run
    backward := (A.backward len).run
    endo := (A.forward len).isEndo
    undo := A.undo ct hd len
    label := ?_
  }
  intro j hj
  have lt : j < J.points.length := J.length.symm ▸ J.small j hj
  have he := congrArg (fun l : List R => l[j]?.getD 0) (A.forward_forms ct hd len)
  simp only [forms, List.getElem?_map, List.getElem?_eq_getElem lt,
    Option.map_some, Option.getD_some] at he
  rw [List.getElem?_eq_getElem lt, Option.getD_some]
  exact he

end Slots

/-- The carrier consists of t successive dual number extensions of F. -/
def concreteSetup (ct : ∀ u : F, u + u = 0) (G : Graph)
    {N t : Nat} (rank : t ≤ N)
    (deg : ∀ v, v < N → G.complement.degree (List.range N) v < t)
    (a : Nat → F) (inj : ∀ i, i < N → ∀ j, j < N → a i = a j → i = j) :
    Setup G N t a (tower ct t).carrier Nat where
  model := (tower ct t).model
  rank := (tower ct t).rank
  pres := (tower ct t).free.presentation
  fixed c := ⟨c,rfl⟩
  basis v hv := (makeSlots G hv rank (deg v hv)).localBasis a ct
    (tower ct t).free (tower ct t).rank inj
  size v hv := (makeSlots G hv rank (deg v hv)).size

/-- No additional algebraic hypotheses are needed to instantiate a residual
    instance. This includes the empty instance at rank zero. -/
theorem setup_exists (ct : ∀ u : F, u + u = 0) (G : Graph)
    {N t : Nat} (rank : t ≤ N)
    (deg : ∀ v, v < N → G.complement.degree (List.range N) v < t)
    (a : Nat → F) (inj : ∀ i, i < N → ∀ j, j < N → a i = a j → i = j) :
    Nonempty (Setup G N t a (tower ct t).carrier Nat) :=
  ⟨concreteSetup ct G rank deg a inj⟩


/-- A label is just the corresponding entry of the sampling list. -/
def residual (ct : ∀ x : F, x + x = 0) (G : Graph) {N t : Nat}
    (rank : t ≤ N) (deg : ∀ v, v < N → G.complement.degree (List.range N) v < t)
    (values : List F) (nd : values.Nodup) (large : N ≤ values.length) :=
  concreteSetup ct G rank deg (point values) (point_injective nd large)

/-- One-sided detection and the local loop budget, with the square-zero
    algebra and all local basis maps constructed inside Lean. -/
theorem concrete_main [DecidableEq F] (G : Graph) {V : List Nat} {k : Nat}
    (nd : V.Nodup) (le : k ≤ V.length) (ct : ∀ x : F, x + x = 0)
    (values : List F) (distinct : values.Nodup) (size : 128 * (V.length+1) ≤ values.length) :
    ∃ (W : List Nat) (t : Nat), W ⊆ V ∧ W.Nodup ∧ W.length ≤ V.length ∧
      t = W.length - (V.length - k) ∧ t ≤ k ∧
      (0 < t → Cost.storage V.length W.length t ≤ V.length^2 + 26 * V.length * 2^k) ∧
      ∃ (rank : t ≤ W.length) (large : W.length ≤ values.length)
        (deg : ∀ i, i < W.length →
          (G.relabel W).complement.degree (List.range W.length) i < t),
      let D := residual ct (G.relabel W) rank deg values distinct large
      let samples := values.length ^ (Sieve.names W.length).length
      (∀ f, Cost.search D.pres t (D.jobs f) ≤ 49 * V.length * k^4 * 2^k) ∧
      (¬ G.Colorable V (V.length - k) → ∀ xs ys, (xs ++ ys).Perm (Sieve.names W.length) →
        D.hits values xs ys = 0) ∧
      (G.Colorable V (V.length - k) → ∃ xs ys, (xs ++ ys).Perm (Sieve.names W.length) ∧
        128 * (samples - D.hits values xs ys) < samples) := by
  obtain ⟨W,t,sub,nw,len,eq,bnd,deg,mem,ok⟩ := over_field G nd le ct values distinct size
  have rank : t ≤ W.length := by omega
  have large : W.length ≤ values.length := by omega
  exact ⟨W,t,sub,nw,len,eq,bnd,mem,rank,large,deg,
    ok _ _ (residual ct (G.relabel W) rank deg values distinct large)⟩

end DualColoring
