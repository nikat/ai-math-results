import MSSC.Multinomial

/-!
Integer conditional expectations for a prescribed sequence of colour
histograms. The multiplicity counts the choices of remaining labelled
positions for a fixed word of colours.
-/
namespace MSSC.Covering

abbrev Tint := Fin 3
abbrev Shape := List (List Tint)

/-- The concrete meaning of an ordered split, including empty parts. -/
def Arranged : Shape → List Tint → Prop
  | [], w => w = []
  | q :: rest, w => ∃ u v, w = u ++ v ∧ u.Perm q ∧ Arranged rest v

theorem Arranged.flatten_perm {B : Shape} {w : List Tint} (h : Arranged B w) :
    w.Perm B.flatten := by
  induction B generalizing w with
  | nil => change w = [] at h; subst w; exact .refl _
  | cons q rest ih =>
    obtain ⟨u,v,rfl,eq,tail⟩ := h
    exact (eq.append_right v).trans ((ih tail).append_left q)

def place (c : Tint) : Shape → Option Shape
  | [] => none
  | [] :: rest => place c rest
  | (a :: q) :: rest =>
    if c ∈ a :: q then some (((a :: q).erase c) :: rest) else none

theorem place_perm {c : Tint} {B R : Shape} (h : place c B = some R) :
    B.flatten.Perm (c :: R.flatten) := by
  induction B with
  | nil => contradiction
  | cons q rest ih =>
    cases q with
    | nil => exact ih h
    | cons a q =>
      rw [place] at h
      split at h
      · rename_i ok
        cases h
        exact (List.perm_cons_erase ok).append_right rest.flatten
      · contradiction

private theorem emptyPart (B : Shape) (w : List Tint) : Arranged ([] :: B) w ↔ Arranged B w := by
  constructor
  · rintro ⟨u,v,rfl,eq,h⟩
    rw [eq.eq_nil]; exact h
  · intro h
    exact ⟨[],w,rfl,.refl _,h⟩

theorem arranged_step (B : Shape) (c : Tint) (w : List Tint) :
    Arranged B (c :: w) ↔ ∃ R, place c B = some R ∧ Arranged R w := by
  induction B with
  | nil => simp [Arranged,place]
  | cons q rest ih =>
    cases q with
    | nil => rw [emptyPart,place]; exact ih
    | cons a q =>
      constructor
      · rintro ⟨u,v,eq,perm,h⟩
        cases u with
        | nil => cases perm.nil_eq
        | cons d u =>
          obtain ⟨rfl,rfl⟩ := List.cons.inj eq
          obtain ⟨mem,more⟩ := List.cons_perm_iff_perm_erase.mp perm
          exact ⟨((a::q).erase c)::rest,by rw [place,ite_eq_left mem],u,v,rfl,more,h⟩
      · rintro ⟨R,step,h⟩
        rw [place] at step
        split at step
        · rename_i ok
          cases step
          obtain ⟨u,v,rfl,perm,tail⟩ := h
          exact ⟨c::u,v,rfl,List.cons_perm_iff_perm_erase.mpr ⟨ok,perm⟩,tail⟩
        · contradiction

def partCount : Shape → Nat
  | [] => 1
  | q::qs => classCount q * partCount qs

theorem partCount_pos (B : Shape) : 0 < partCount B := by
  induction B with
  | nil => exact Nat.zero_lt_one
  | cons q rest ih => exact Nat.mul_pos (classCount_pos q) ih

def weight : Option Shape → Nat
  | none => 0
  | some B => partCount B * mult B.flatten

/-- Evaluate the conditional mass by deleting the colours in the given
prefix. This uses factorials and the current histograms only. -/
def mass : List Tint → Option Shape → Nat
  | [], state => weight state
  | c::cs, state => mass cs (state.bind (place c))

theorem mass_none (w : List Tint) : mass w none = 0 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem tint_sum (xs : List Tint) (f : Tint → Nat) :
    (xs.map f).sum = xs.count 0 * f 0 + xs.count 1 * f 1 + xs.count 2 * f 2 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have cases3 : a = 0 ∨ a = 1 ∨ a = 2 :=
      (by decide : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2) a
    rcases cases3 with rfl|rfl|rfl <;>
      simp [ih, Nat.add_mul] <;> omega

private theorem one_colour (q : List Tint) (rest : Shape) (hq : q ≠ []) (c : Tint) :
    (q ++ rest.flatten).count c * weight (place c (q::rest)) =
      (if c ∈ q then classCount (q.erase c) else 0) * partCount rest * mult (q ++ rest.flatten) := by
  cases q with
  | nil => contradiction
  | cons a q =>
    rw [place]
    split
    · rename_i hc
      have h := mult_erase (c := c) (q := (a::q) ++ rest.flatten) (List.mem_append_left _ hc)
      rw [List.erase_append_left _ hc] at h
      rw [weight, partCount, List.flatten_cons, ← h]
      ac_rfl
    · simp [weight]

theorem weight_sum (B : Shape) (xs : List Tint) (h : xs.Perm B.flatten) (ne : xs ≠ []) :
    (xs.map (fun c => weight (place c B))).sum = weight (some B) := by
  induction B with
  | nil => exact (ne h.eq_nil).elim
  | cons q rest ih =>
    by_cases e : q = []
    · subst q
      have next := ih h
      simpa only [place, weight,partCount,show classCount [] = 1 from rfl,
        Nat.one_mul,List.flatten_cons,List.nil_append] using next
    rw [tint_sum, h.count_eq 0, h.count_eq 1, h.count_eq 2, List.flatten_cons,
      one_colour q rest e, one_colour q rest e, one_colour q rest e, weight,
      partCount,List.flatten_cons, classCount_step q e]
    simp only [Nat.add_mul]

/-- Additivity over all available labelled positions. The prefix is just
a word of colours. Repeated colours in the remaining list count separately. -/
theorem mass_sum (B : Shape) (pre xs : List Tint)
    (h : (pre ++ xs).Perm B.flatten) (ne : xs ≠ []) :
    (xs.map (fun c => mass (pre ++ [c]) (some B))).sum = mass pre (some B) := by
  induction pre generalizing B with
  | nil => exact weight_sum B xs h ne
  | cons c pre ih =>
    simp only [List.cons_append, mass, Option.bind_some]
    cases e : place c B with
    | none =>
      have z (us : List Tint) : (us.map (fun _ => (0:Nat))).sum = 0 := by
        induction us with
        | nil => rfl
        | cons _ _ hs => simp [hs]
      simp [mass_none,z]
    | some R => exact ih R (h.trans (place_perm e)).cons_inv

private theorem finished_mass {B : Shape} (h : B.flatten = []) :
    mass [] (some B) = 1 ∧ Arranged B [] := by
  induction B with
  | nil => exact ⟨rfl,rfl⟩
  | cons q rest ih =>
    obtain ⟨rfl,eq⟩ := List.append_eq_nil_iff.mp (show q ++ rest.flatten = [] from h)
    exact ⟨by simpa only [mass,weight,partCount,show classCount [] = 1 from rfl,
      Nat.one_mul,List.flatten_cons,List.nil_append] using (ih eq).1,
      (emptyPart _ _).mpr (ih eq).2⟩

/-- Once every position has been assigned, there is either one completion
or none. Splits that satisfy the same colour test never inflate the count. -/
theorem mass_final (B : Shape) (w : List Tint) (h : w.Perm B.flatten) :
    (mass w (some B) = 1 ∧ Arranged B w) ∨ (mass w (some B) = 0 ∧ ¬ Arranged B w) := by
  induction w generalizing B with
  | nil => exact .inl (finished_mass h.nil_eq.symm)
  | cons c w ih =>
    rw [mass, arranged_step]
    cases e : place c B with
    | none => exact .inr ⟨by simp [e, mass_none],by simp⟩
    | some R =>
      simpa [e] using ih R (h.trans (place_perm e)).cons_inv

end MSSC.Covering
