import DualColoring.DirectGreedy

/-!
# Constructing and checking colors

The output function is read on the original finite vertex list. Restoration
chooses the first permitted color from the original palette. The recursive
call and the chosen color are shared across all uses of the extended map.
-/

namespace DualColoring.Direct
open Sieve Circuit

abbrev Colors := Nat → Nat

def Proper (G : Graph) (V : List Nat) (r : Nat) (c : Colors) : Prop :=
  (∀ x ∈ V, c x < r) ∧ ∀ x ∈ V, ∀ y ∈ V, G.adj x y = true → c x ≠ c y

def check (G : Graph) (V : List Nat) (r : Nat) (c : Colors) : Bool :=
  V.all fun x => decide (c x < r) && V.all fun y => !G.adj x y || c x != c y

theorem check_iff (G : Graph) (V : List Nat) (r : Nat) (c : Colors) :
    check G V r c = true ↔ Proper G V r c := by
  simp only [check,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,bne_iff_ne]
  constructor
  · intro h
    exact ⟨fun x hx => (h x hx).1, fun x hx y hy edge =>
      ((h x hx).2 y hy).resolve_left (by simp [edge])⟩
  · rintro ⟨a,b⟩ x hx
    refine ⟨a x hx,fun y hy => ?_⟩
    cases e : G.adj x y with
    | false => exact .inl rfl
    | true => exact .inr (b x hx y hy e)

def assign : Blocks → Colors
  | [] => fun _ => 0
  | b::p =>
    let old := assign p
    let i := p.length
    fun x => if x ∈ b then i else old x

theorem assign_proper {G : Graph} {V : List Nat} {p : Blocks} (hp : G.Partition V p) :
    Proper G V p.length (assign p) := by
  obtain ⟨perm,good⟩ := hp
  suffices Proper G p.flatten p.length (assign p) from
    ⟨fun _ h => this.1 _ (perm.symm.subset h),
      fun _ h _ g => this.2 _ (perm.symm.subset h) _ (perm.symm.subset g)⟩
  clear perm
  induction p with
  | nil => simp [Proper]
  | cons b p ih =>
    obtain ⟨v,c⟩ := ih (fun _ h => good _ (List.mem_cons_of_mem _ h))
    have no := (good b (List.mem_cons_self ..)).2
    have elsewhere (x : Nat) (hx : x ∈ b++p.flatten) (h : x ∉ b) :=
      (List.mem_append.mp hx).resolve_left h
    rw [List.flatten_cons,List.length_cons,assign]
    constructor
    · intro x hx
      by_cases h : x ∈ b
      · simp [h]
      · simpa [h] using Nat.lt_succ_of_lt (v _ (elsewhere _ hx h))
    · intro x hx y hy e
      by_cases a : x ∈ b <;> by_cases d : y ∈ b
      · rw [no x a y d] at e; contradiction
      · exact (show p.length ≠ assign p y from Ne.symm (Nat.ne_of_lt (v y (elsewhere _ hy d)))) |>
          fun h => by simpa only [ite_eq_left a,ite_eq_right d] using h
      · simpa only [ite_eq_left d,ite_eq_right a] using Nat.ne_of_lt (v x (elsewhere _ hx a))
      · simpa only [ite_eq_right d,ite_eq_right a] using c x (elsewhere _ hx a) y (elsewhere _ hy d) e

def unused (bad : List Nat) (r : Nat) :=
  ((List.range r).find? fun i => decide (i ∉ bad)).getD 0

theorem unused_spec {bad : List Nat} {r : Nat} (h : bad.length < r) :
    unused bad r < r ∧ unused bad r ∉ bad := by
  unfold unused
  cases e : (List.range r).find? (fun i => decide (i ∉ bad)) with
  | none =>
    have sub : List.range r ⊆ bad := by
      intro i hi
      exact Classical.byContradiction fun hn => List.find?_eq_none.mp e i hi (decide_eq_true hn)
    have le := List.nodup_range.length_le_of_subset sub
    rw [List.length_range] at le
    omega
  | some i =>
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some e),
      by simpa using List.find?_some e⟩

def addColor (G : Graph) (V : List Nat) (r v : Nat) (c : Colors) : Colors :=
  let new := unused ((V.filter (G.adj v)).map c) r
  fun x => if x=v then new else c x

theorem add_proper {G : Graph} {V : List Nat} {r v : Nat} {c : Colors}
    (_hv : v ∈ V) (deg : G.degree V v < r)
    (ok : Proper G (V.erase v) r c) : Proper G V r (addColor G V r v c) := by
  let i := unused ((V.filter (G.adj v)).map c) r
  have hs : i < r ∧ i ∉ (V.filter (G.adj v)).map c :=
    unused_spec (by rw [List.length_map]; exact deg)
  have fresh (y : Nat) (hy : y ∈ V) (e : G.adj v y) : i ≠ c y :=
    fun eq => hs.2 (List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hy,e⟩,eq.symm⟩)
  have old (y : Nat) (hy : y ∈ V) (ne : y ≠ v) : y ∈ V.erase v :=
    (List.mem_erase_of_ne ne).mpr hy
  constructor
  · intro x hx
    by_cases h : x=v
    · simpa [addColor,h] using hs.1
    · simpa [addColor,h] using ok.1 _ (old _ hx h)
  · intro x hx y hy e
    by_cases a : x=v <;> by_cases b : y=v
    · subst x; subst y; simp [G.loopless] at e
    · subst x; simpa [addColor,b] using fresh y hy e
    · subst y
      simpa [addColor,a] using Ne.symm (fresh x hx ((G.symm _ _).trans e))
    · simpa [addColor,a,b] using ok.2 x (old x hx a) y (old y hy b) e

theorem erase_shorter {V : List Nat} {v : Nat} (h : v ∈ V) :
    (V.erase v).length < V.length := by
  have e := (List.perm_cons_erase h).length_eq
  rw [List.length_cons] at e
  omega

def restore (G : Graph) (V : List Nat) (r : Nat) (c : Colors) : Colors :=
  match _h : V.find? (fun v => decide (G.degree V v < r)) with
  | none => c
  | some v =>
    let old := restore G (V.erase v) r c
    addColor G V r v old
termination_by V.length
decreasing_by exact erase_shorter (List.mem_of_find?_eq_some _h)

theorem restore_proper {G : Graph} {V : List Nat} {r : Nat} {c : Colors}
    (h : Proper G (G.peel V r) r c) : Proper G V r (restore G V r c) := by
  rw [restore]
  rw [Graph.peel] at h
  split
  next e => rw [e] at h; exact h
  next v e =>
    have hv := List.mem_of_find?_eq_some e
    have lt := erase_shorter hv
    rw [e] at h
    have hd : G.degree V v < r := by simpa using List.find?_some e
    exact add_proper hv hd (restore_proper (V := V.erase v) h)
termination_by V.length

variable (X : Input)

def color (p : Blocks) :=
  restore X.graph X.vertices X.r (assign (relist X.remaining p))

theorem color_proper {p : Blocks} (h : Goal X.reduced X.N X.t p) :
    Proper X.graph X.vertices X.r (color X p) := by
  obtain ⟨hp,g⟩ := relist_partition (G := X.graph) (W := X.remaining) h
  have len := X.graph.gain_add_parts hp
  have b : (relist X.remaining p).length ≤ X.r := by
    change Graph.gain (relist X.remaining p) = X.remaining.length - X.r at g
    omega
  have ok := assign_proper hp
  exact restore_proper ⟨fun x hx => Nat.lt_of_lt_of_le (ok.1 x hx) b,ok.2⟩

def checked (p : Blocks) : Option Colors :=
  let c := color X p
  if check X.graph X.vertices X.r c then some c else none

theorem checked_eq {p : Blocks} (h : Goal X.reduced X.N X.t p) :
    checked X p = some (color X p) := by
  simp [checked,(check_iff _ _ _ _).mpr (color_proper X h)]

theorem checked_proper {p : Blocks} {c : Colors} (e : checked X p = some c) :
    Proper X.graph X.vertices X.r c := by
  unfold checked at e
  dsimp only at e
  split at e
  next h =>
    obtain rfl := Option.some.inj e
    exact (check_iff _ _ _ _).mp h
  contradiction

end DualColoring.Direct
