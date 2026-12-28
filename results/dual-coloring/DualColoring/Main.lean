import DualColoring.Coordinate
import DualColoring.Cost

/-!
# Conditional correctness of the local search

Only the residual vertices need local bases. The graph, the input order
and the target are arbitrary. The existence and implementation of the
algebraic data are separate from the following conditional result.
-/
namespace DualColoring
open Lean.Grind Circuit Sieve Projection Substitution Local

variable {F R ι : Type} [CommSemiring F] [CommSemiring R]

/-- Interface for the algebraic data of one reduced instance. -/
structure Setup (G : Graph) (N t : Nat) (a : Nat → F) (R ι : Type) [CommSemiring R] where
  model : Model F R
  rank : model.e.length = t
  pres : Presentation ι R
  fixed : ∀ c, pres.scalar (model.emb c)
  basis : ∀ v, v < N → Basis pres G.choices (model.label a) v
  size : ∀ v (h : v < N), (basis v h).active.length ≤ G.complement.degree (List.range N) v

namespace Setup

variable {G : Graph} {N t : Nat} {a : Nat → F} (D : Setup G N t a R ι)

def entry (f : Edge → F) (v : Nat) : R :=
  if h : v < N then
    (D.basis v h).evaluate (D.model.y f) (fun i => if _hi : i < v then entry f i else 0)
  else 0
termination_by v

theorem entry_eq [DecidableEq ι] (f : Edge → F) (v : Nat) (hv : v < N) :
    D.entry f v = root G.choices (D.model.label a) (D.model.y f) v := by
  rw [entry, dif_pos hv]
  apply (D.basis v hv).evaluate_eq _ D.model.ct (D.model.label_square a) (fun _ _ => D.fixed _)
  intro j hj
  have h := (D.basis v hv).below j hj
  rw [dif_pos h]
  exact entry_eq f _ (Nat.lt_trans h hv)
termination_by v

/-- The test reads one top coordinate after evaluating all local roots. -/
def test (f : Edge → F) : F :=
  D.model.top (activeProd (D.entry f) (fun _ => true) N)

theorem test_eq [DecidableEq ι] (chosen outside : List Edge)
    (hd : (chosen ++ outside).Perm (names N)) (xs ys : List F) :
    D.test (tagValue chosen outside xs ys) =
    Detection.sparseEval (terms (vandermonde a) G N t) chosen outside xs ys := by
  let f := tagValue chosen outside xs ys
  have eq (m : Nat) (h : m ≤ N) :
      activeProd (D.entry f) (fun _ => true) m =
        activeProd (root G.choices (D.model.label a) (D.model.y f)) (fun _ => true) m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [activeProd, activeProd, D.entry_eq f m (by omega), ih (by omega)]
  rw [test, eq N (Nat.le_refl _), D.model.circuit_top a G N chosen outside hd xs ys, D.rank]

def hits [DecidableEq F] (values : List F) (chosen outside : List Edge) : Nat :=
  (Detection.trials values outside.length chosen.length).countP fun pair =>
    decide (D.test (tagValue chosen outside pair.2 pair.1) ≠ 0)

theorem hits_eq [DecidableEq F] [DecidableEq ι] (values : List F)
    (chosen outside : List Edge) (h : (chosen ++ outside).Perm (names N)) :
    D.hits values chosen outside =
      Detection.sparseHits values (terms (vandermonde a) G N t) chosen outside := by
  simp only [hits, Detection.sparseHits, D.test_eq chosen outside h]

def jobs (f : Edge → F) : List (List (ι × R)) :=
  (List.range N).map fun v =>
    if h : v < N then
      let B := D.basis v h
      B.active.map fun i => (i, B.forward (if B.leaf i < v then D.entry f (B.leaf i) else 0))
    else []

theorem budget {n k : Nat} (count : N ≤ n) (rank : t ≤ k)
    (deg : ∀ v, v < N → G.complement.degree (List.range N) v < t)
    (f : Edge → F) : Cost.search D.pres t (D.jobs f) ≤ 49 * n * k^4 * 2^k := by
  apply Cost.search_bound D.pres _ rank
  · intro ps hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    have lt := List.mem_range.mp hv
    rw [dif_pos lt, List.length_map]
    exact Nat.lt_of_le_of_lt (D.size v lt) (deg v lt)
  · simpa [jobs] using count

end Setup

/-- The reduced graph is independent of samples and of any supplied local
basis data. The names may be counted in an order that starts with a witness.
This order only reindexes the independent draws. The test itself takes the
edge assignment and has no witness parameter. -/
theorem conditional_main [DecidableEq F]
    (G : Graph) {V : List Nat} {k : Nat} (nd : V.Nodup) (le : k ≤ V.length)
    (law : Detection.Laws F) (ct : ∀ x : F, x + x = 0) (one : (1 : F) ≠ 0)
    (mul : ∀ x y : F, x ≠ 0 → y ≠ 0 → x * y ≠ 0)
    (a : Nat → F) (inj : ∀ i, i < V.length → ∀ j, j < V.length → a i = a j → i = j)
    (values : List F) (distinct : values.Nodup) (size : 128 * (V.length+1) ≤ values.length) :
    ∃ (W : List Nat) (t : Nat), W ⊆ V ∧ W.Nodup ∧ W.length ≤ V.length ∧
      t = W.length - (V.length - k) ∧ t ≤ k ∧
      (∀ i, i < W.length → (G.relabel W).complement.degree (List.range W.length) i < t) ∧
      (0 < t → Cost.storage V.length W.length t ≤ V.length^2 + 26 * V.length * 2^k) ∧
      ∀ (A I : Type) [CommSemiring A] [DecidableEq I]
        (D : Setup (G.relabel W) W.length t a A I),
      let samples := values.length ^ (names W.length).length
      (∀ f, Cost.search D.pres t (D.jobs f) ≤ 49 * V.length * k^4 * 2^k) ∧
      (¬ G.Colorable V (V.length - k) → ∀ xs ys, (xs ++ ys).Perm (names W.length) →
        D.hits values xs ys = 0) ∧
      (G.Colorable V (V.length - k) → ∃ xs ys, (xs ++ ys).Perm (names W.length) ∧
        128 * (samples - D.hits values xs ys) < samples) := by
  obtain ⟨W,t,sub,nw,len,eq,bnd,deg,out⟩ :=
    graph_sieve G nd le law ct one mul a inj values distinct size
  dsimp only at out
  refine ⟨W,t,sub,nw,len,eq,bnd,deg,fun ht =>
    Cost.storage_bound ht (by omega) len bnd,?_⟩
  intro A I _ _ D
  refine ⟨D.budget len bnd deg, ?_, ?_⟩
  · intro no xs ys hp
    rw [D.hits_eq values xs ys hp]
    exact out.1 no xs ys
  · intro yes
    obtain ⟨xs,ys,hp,prob⟩ := out.2 yes
    refine ⟨xs,ys,hp,?_⟩
    rw [D.hits_eq values xs ys hp]
    exact prob

end DualColoring
