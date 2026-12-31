import ClockSpectra.Pump

/-!
# Signed orbits of small sets of prefixes

A state tracks an unordered list of input prefixes and one bit. After each
production the bit changes by one plus the sum of the next flips. Returning
to the initial prefixes with bit one would be necessary for an odd identity.
-/
namespace ClockSpectra.Lift
open Pump Profile

abbrev Nodes := List (List Bool)
abbrev State := Nodes × Bool

def charge (P : Rules) (w : W) (S : Nodes) :=
  S.foldr (fun p z => parity (run P w p) ^^ z) false

theorem charge_perm (P : Rules) (w : W) {S T : Nodes} (h : S.Perm T) :
    charge P w S = charge P w T :=
  h.foldr_eq' (f := fun p z => parity (run P w p) ^^ z)
    (fun _ _ _ _ _ => Bool.xor_left_comm ..) false

theorem charge_join (P : Rules) (u v : W) (S : Nodes) :
    charge P (u ++ v) S = (charge P u S ^^ charge P v (S.map (feed P u))) := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    simp only [charge, List.foldr_cons, List.map_cons, run_append, parity_append] at *
    rw [ih, Bool.xor_assoc, Bool.xor_left_comm (parity (run P v _)), Bool.xor_assoc]

theorem feed_zero {P : Rules} {w : W} (h : Realizes P w zero) (xs : List Bool) :
    feed P w xs = xs := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    rw [feed, show parity w = false from h.2 [], Bool.xor_false]
    exact congrArg (List.cons x) (ih (realizes_step h x))

theorem charge_zero {P : Rules} {w : W} (h : Realizes P w zero) (S : Nodes) :
    charge P w S = false := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    change (parity (run P w p) ^^ charge P w S) = false
    rw [h.2 p, ih]; rfl

def step (P : Rules) (s : State) (i : Fin 3) : State :=
  ⟨s.1.map (feed P (P i)), !(s.2 ^^ charge P (P i) s.1)⟩

/-- A cheap filter. Each match still requires a permutation proof. -/
def key (S : Nodes) := S.foldr (fun p n =>
  n + 2 ^ (p.foldr (fun x a => 2*a + x.toNat) 1)) (0 : Nat)

def has (G : List State) (t : State) :=
  G.any fun u => (u.2 == t.2) && (key u.1 == key t.1) && u.1.isPerm t.1

def good (P : Rules) (S : Nodes) (G : List State) :=
  G.contains (S,false) && G.all fun s =>
    (!s.2 || !s.1.isPerm S) && (List.finRange 3).all fun i => has G (step P s i)

theorem walk {P : Rules} {G : List State}
    (hc : ∀ s ∈ G, ∀ i, has G (step P s i) = true) (w : W) {s} (hs : s ∈ G) :
    ∃ t ∈ G, (s.1.map (feed P (w.flatMap P))).Perm t.1 ∧
      t.2 = (s.2 ^^ charge P (w.flatMap P) s.1 ^^ parity w) := by
  induction w generalizing s with
  | nil =>
    refine ⟨s,hs,?_⟩
    simp [show feed P [] = id from funext (feed_zero (realizes_nil P)),
      charge_zero (realizes_nil P)]
  | cons i w ih =>
    have h := hc s hs i
    simp only [has, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.isPerm_iff, step] at h
    obtain ⟨u,hu,⟨he,_⟩,hm⟩ := h
    obtain ⟨t,ht,hp,hb⟩ := ih hu
    refine ⟨t,ht,?_,?_⟩
    · rw [List.flatMap_cons, show feed P (P i ++ w.flatMap P) =
        feed P (w.flatMap P) ∘ feed P (P i) from funext (feed_join P _ _), ←List.map_map]
      exact (hm.symm.map _).trans hp
    · rw [hb, he, charge_perm P _ hm, List.flatMap_cons, charge_join, parity_cons]
      simp

theorem even {P : Rules} {S : Nodes} {G : List State} (h : good P S G = true)
    {n} (hw : TokenLength P zero n) : n % 2 ≠ 1 := by
  obtain ⟨w,rfl,hr⟩ := hw
  simp only [good, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at h
  obtain ⟨t,ht,hp,hb⟩ := walk (P := P)
    (fun s hs i => (h.2 s hs).2 _ (List.mem_finRange i)) w h.1
  rw [show feed P (w.flatMap P) = id from funext (feed_zero hr), List.map_id] at hp
  have he := (h.2 t ht).1
  rw [hb, charge_zero hr, List.isPerm_iff.mpr hp.symm] at he
  simpa [parity] using he

end ClockSpectra.Lift
