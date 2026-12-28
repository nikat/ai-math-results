import HartBasis.SingleLower
import HartBasis.SingleWitness
import HartBasis.Projection

/-!
One law minimizes total size among finite bases. Use a
spanning forest at each conjunction node before measuring a law. Basis
means validity plus derivability of every instance of Hart's five laws.
Hart's Theorem 9 provides the final transfer to semantic completeness.
-/
namespace HartBasis.Schema
open SingleLower Hexagon

def twoSlots (p : Law) := ∃ code decode, slots code decode p.1 ∧ slots code decode p.2

def cost (p : Law) := weight p.1 + weight p.2

def projected (p : Law) := size (erase p.1) + size (erase p.2)
def equalities (p : Law) := edges p.1 + edges p.2
def quantifiers (p : Law) := binders p.1 + binders p.2

def tally (c : Law → Nat) (L : Family) := (L.map c).sum
def total := tally cost

theorem splitTotal (L : Family) :
    total L = tally projected L + tally equalities L + tally quantifiers L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have e : cost p = projected p + equalities p + quantifiers p := by
      unfold cost projected equalities quantifiers
      rw [splitWeight, splitWeight]
      omega
    simp only [total, tally, List.map_cons, List.sum_cons] at *
    omega

theorem memberBound (c : Law → Nat) {L : Family} {p : Law} (hp : p ∈ L) :
    c p ≤ tally c L := by
  induction L with
  | nil => simp at hp
  | cons x xs ih =>
    change c p ≤ c x + tally c xs
    rcases List.mem_cons.mp hp with rfl | h
    · omega
    · have := ih h
      omega

private theorem distinctMembers (c : Law → Nat) {L : Family} {p r : Law} (hp : p ∈ L)
    (hr : r ∈ L) (hne : p ≠ r) : c p + c r ≤ tally c L := by
  induction L with
  | nil => simp at hp
  | cons x xs ih =>
    change c p + c r ≤ c x + tally c xs
    rcases List.mem_cons.mp hp with e | h <;> rcases List.mem_cons.mp hr with f | k
    · exact (hne (e.trans f.symm)).elim
    · rw [e]
      exact Nat.add_le_add_left (memberBound c k) _
    · rw [f]
      have := memberBound c h
      omega
    · have := ih h k
      omega

theorem positiveBit (n : Bool → Bool) (v : Nat → Bool) (x : T Nat) (h : negs x = 0) :
    dv n v x = bv v x := by
  induction x <;> simp_all [negs, dv, bv]

/-- A valid projection distinguishing a defective negation has ≥2 negations. -/
theorem bitCost (p : Law) (h : Valid p) (n : Bool → Bool)
    (bad : ∃ v, dv n v (erase p.1) ≠ dv n v (erase p.2)) : 2 ≤ projected p := by
  unfold projected size
  apply Classical.byContradiction
  intro small
  have t := boolean h (fun _ => true)
  rw [allTrue _ (by omega), allTrue _ (by omega)] at t
  have iff0 : negs (erase p.1) = 0 ↔ negs (erase p.2) = 0 := by simpa using t
  obtain ⟨v, hv⟩ := bad
  rw [positiveBit n v _ (by omega), positiveBit n v _ (by omega), boolean h] at hv
  exact hv rfl

/-- Choose a law failing in the hexagon. If it fails all three tests,
the certificate forces nine units of cost. Otherwise a different law
contributes two or more negations, and the first law costs at least seven. -/
theorem projectedTotal {L : Family} (h : Basis L) (slotsOK : ∀ p ∈ L, twoSlots p) :
    9 ≤ tally projected L := by
  obtain ⟨p,hp,hx⟩ := needsHex h.2
  have bp := boolean (h.1 p hp)
  have big : 7 ≤ projected p := by
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨v,hv⟩ := hx
    exact hv (short _ _ bp (Nat.le_of_lt_succ small) v)
  obtain ⟨i,hi,bi⟩ := needsId h.2
  obtain ⟨c,hc,bc⟩ := needsTop h.2
  by_cases pi : p = i
  · subst i
    by_cases pc : p = c
    · subst c
      have both : 9 ≤ projected p := projectedLower _ _ (slotsOK p hp) bp hx bi bc
      exact Nat.le_trans both (memberBound projected hp)
    · have := distinctMembers projected hp hc pc
      have := bitCost c (h.1 c hc) _ bc
      omega
  · have := distinctMembers projected hp hi pi
    have := bitCost i (h.1 i hi) _ bi
    omega

theorem minimumTotal {L : Family} (h : Basis L) (slotsOK : ∀ p ∈ L, twoSlots p) :
    11 ≤ total L := by
  obtain ⟨e,he,pe⟩ := needsEdge h
  obtain ⟨q,hq,pq⟩ := needsBinder h
  have epos : 0 < tally equalities L := Nat.lt_of_lt_of_le pe (memberBound equalities he)
  have qpos : 0 < tally quantifiers L := Nat.lt_of_lt_of_le pq (memberBound quantifiers hq)
  have := projectedTotal h slotsOK
  rw [splitTotal]
  omega

theorem candidateSlots : twoSlots candidate := by
  exact ⟨fun i => decide (i = 1), fun b => if b then 1 else 0, by
    simp [candidate, singleRhs, wk, diag, fresh, ren, slots]⟩

theorem candidateCost : cost candidate = 11 := by decide +kernel

theorem noEmpty : ¬ Basis [] := by
  intro h
  obtain ⟨p,hp,_⟩ := needsBinder h
  simp at hp

/-- Specialize the total bound to a singleton. -/
theorem minimum {p : Law} (h : Basis [p]) (two : twoSlots p) : 11 ≤ cost p := by
  have bound := minimumTotal h (by simpa using two)
  simpa [total, tally] using bound

/-- The minimum number of laws is one. The exhibited singleton also
minimizes total cost among finite bases with at most two slots per law. -/
theorem optimal :
    (¬ Basis []) ∧ Basis [candidate] ∧ twoSlots candidate ∧ total [candidate] = 11 ∧
    ∀ L : Family, Basis L → (∀ p ∈ L, twoSlots p) → 11 ≤ total L :=
  ⟨noEmpty, candidateBasis, candidateSlots, by simp [total, tally, candidateCost],
    fun _ => minimumTotal⟩

end HartBasis.Schema
