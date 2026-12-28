import DualColoring.UniformSlots
import DualColoring.UniformBounds
import DualColoring.UniformField
import DualColoring.UniformCells
import DualColoring.UniformFactor
import DualColoring.UniformRows

/-!
# Uniform local evaluation

Only word arrays and lists of handles enter the executable recursion.
Graph-specific slots are produced on demand. Earlier roots are addressed
directly by vertex number. The tower and Family objects occur in proofs.
-/
namespace DualColoring.Uniform
open Binary RAM RAM.Word Square Convolution Circuit

abbrev Bank := Array Vec

variable {G : Graph} {N t : Nat}

def multiplier (K : Engine) (v : Fin N) (J : Slots G v.val N t)
    (e : Vec) (a : Bank) (i : Nat) : Work (Nat × Vec) := do
  let x ← tick (64*(t+1)) (if i ∈ J.active then a[slotLeaf J i]?.getD e else e)
  let y ← change K.tab K.zero K.one t true J.points x
  tick 4 (i,y)

/-- The first charge covers computing the earlier-neighbor prefix, its
padding, and active indices. It allows a linear scan through the survivor
list for each adjacency query in splitEarlier. -/
def vertex (K : Engine) (G : Graph) (rank : t ≤ N)
    (deg : ∀ v < N, G.complement.degree (List.range N) v < t)
    (xs e : Vec) (a : Bank) (v : Fin N) : Work Vec := do
  let J ← buildSlots G v.isLt rank (deg v v.isLt)
  let x ← init K.tab K.zero K.one J xs
  let is ← tick (16*(t+1)) (List.range t)
  let ps ← walk is (multiplier K v J e a)
  let y ← factor K.tab K.zero t x ps
  change K.tab K.zero K.one t false J.points y

def spec (S : Supply) (G : Graph) (rank : t ≤ N)
    (deg : ∀ v < N, G.complement.degree (List.range N) v < t)
    (large : N ≤ S.values.length) (xs : List Nat) : Family Unit S.carrier N t :=
  ⟨S.param.ct,S.values,S.distinct,S.complete,fun _ => G,rank,fun _ => deg,
   point S.values,point_injective S.distinct large,fun _ => draws S N xs⟩

section
variable (S : Supply) (G : Graph) (rank : t ≤ N)
    (deg : ∀ v < N, G.complement.degree (List.range N) v < t)
    (large : N ≤ S.values.length) (xs : List Nat) {e : Vec} {a : Bank}

local notation "D" => spec S G rank deg large xs

theorem multiplier_rep (v : Fin N)
    (he : Rep S t e 1)
    (ha : ∀ j < v.val, Rep S t (a[j]?.getD e) ((D).value () j)) (i : Nat) :
    Rep S t (multiplier (engine S) v ((D).slots v ()) e a i).val.2 ((D).factors v () i) := by
  let J := (D).slots v ()
  have prev : Rep S t (if i ∈ J.active then a[slotLeaf J i]?.getD e else e)
      (previous J ((D).value ()) i) := by
    unfold previous
    split
    · exact ha _ (J.below _ ‹_›)
    · exact he
  have hh := change_rep true J.length
    (fun j hj => Nat.lt_of_lt_of_le (J.bound _ hj) large) prev
  have equ : Move.apply (tower S.param.ct t).free
      (Move.compile true 0 (J.points.map (point S.values)) []) = ((D).basis v ()).forward :=
    Move.apply_fwd _ ((tower S.param.ct t).rank.trans ((D).pointCount v ()).symm)
  rw [equ] at hh
  exact hh

theorem vertex_rep (v : Fin N) (he : Rep S t e 1)
    (ha : ∀ j < v.val, Rep S t (a[j]?.getD e) ((D).value () j)) :
    Rep S t (vertex (engine S) G rank deg xs.toArray e a v).val ((D).value () v) := by
  let J := (D).slots v ()
  let ps := (walk (List.range t) (multiplier (engine S) v J e a)).val
  have hs : ps.map Prod.fst = List.range t := by
    simp only [ps,walk_val,List.map_map,Function.comp_def,multiplier,bind_val,tick_val]
    exact List.map_id _
  have hb := factor_rep (init_rep S J xs) ps ((D).factors v ()) (by
    intro p hp
    rw [show ps = _ from walk_val _ _] at hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact ⟨List.mem_range.mp hi, multiplier_rep S G rank deg large xs v he ha i⟩)
  rw [hs] at hb
  have hh := change_rep false J.length
    (fun j hj => Nat.lt_of_lt_of_le (J.bound _ hj) large) hb
  have equ : Move.apply (tower S.param.ct t).free
      (Move.compile false 0 (J.points.map (point S.values)) []) = ((D).basis v ()).backward :=
    Move.apply_bwd _ ((tower S.param.ct t).rank.trans ((D).pointCount v ()).symm)
  rw [equ] at hh
  rw [(D).value_eq v]
  simp only [vertex,bind_val,tick_val,buildSlots_eq]
  exact hh

end

theorem vertex_cost (K : Engine) (G : Graph) (rank : t ≤ N)
    (deg : ∀ v < N, G.complement.degree (List.range N) v < t)
    (xs e : Vec) (a : Bank) (v : Fin N) :
    (vertex K G rank deg xs e a v).cost ≤ rootRate K.tab.q N t := by
  let J := makeSlots G v.isLt rank (deg v v.isLt)
  let ps := walk (List.range t) (multiplier K v J e a)
  have all : ps.cost ≤ t * (64*(t+1) + moveRate K.tab.q t + 4 + 4) := by
    have step (i : Nat) (_ : i ∈ List.range t) :
        (multiplier K v J e a i).cost ≤ 64*(t+1) + moveRate K.tab.q t + 4 := by
      simp only [multiplier,bind_cost,tick_cost,tick_val]
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.add_le_add_right
        (change_cost_sharp _ _ _ _ _ _ _ J.length) 4) _
    simpa only [List.length_range] using walk_bound _ _ step
  have len : ps.val.length ≤ t := by simp [ps]
  simp only [vertex,bind_cost,tick_cost,tick_val,buildSlots_eq,rootRate]
  refine Nat.add_le_add (buildSlots_cost _ _ _ _) (Nat.add_le_add (init_cost _ _ _ J _ rank)
    (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add all ?_)))
  exact Nat.add_le_add (factor_cost_sharp _ _ _ _ _ len) (change_cost_sharp _ _ _ _ _ _ _ J.length)

end DualColoring.Uniform
