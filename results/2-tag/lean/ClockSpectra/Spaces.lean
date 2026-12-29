import ClockSpectra.Defs

/-!
# The seven shift spaces

All masks in the proposed list repeat with period two from position three.
On this ambient space the first five bits are a faithful coordinate system.
After deleting the freely adjustable first bit, only eight of the sixteen
four-bit states can belong to a clock under the per-mask bound. Addition
and shift force exactly six possibilities for the set of suffixes of a
nonzero spectrum. This reduction is independent of the number of symbols.
-/

namespace ClockSpectra

/-- The four closure laws used by the classification argument. -/
structure SpectrumLaws (V : Mask → Prop) : Prop where
  zero_mem : V zero
  shift_mem : ∀ {m}, V m → V (shift m)
  add_mem : ∀ {m k}, V m → V k → V (add m k)
  clear_mem : ∀ {m}, V m → V (prepend false (shift m))

/-- The common five-coordinate envelope. -/
def Stable (m : Mask) : Prop := ∀ n, m (n + 5) = m (n + 3)

theorem space_stable {l : Label} {m : Mask} (h : space l m) : Stable m := by
  intro n
  cases l <;> simp only [space] at h
  · exact (h (n+5)).trans (h (n+3)).symm
  · exact (h (n+4)).trans (h (n+2)).symm
  · exact (h (n+3)).trans (h (n+1)).symm
  · exact (h (n+3)).trans (h (n+2))
  · exact (h (n+2)).trans (h n).symm
  · exact (h (n+2)).trans (h (n+1))
  · exact h (n+2)

namespace Window

structure Tail where
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  deriving DecidableEq

abbrev Code := Bool × Tail

def sample (m : Mask) : Code := (m 0, ⟨m 1, m 2, m 3, m 4⟩)

def read (w : Code) : Mask
  | 0 => w.1
  | 1 => w.2.b
  | 2 => w.2.c
  | n+3 => if n % 2 = 0 then w.2.d else w.2.e

@[simp] theorem sample_read (w : Code) : sample (read w) = w := by rfl

theorem stable_read (w : Code) : Stable (read w) := by
  intro n
  change (if (n+2) % 2 = 0 then w.2.d else w.2.e) =
    (if n % 2 = 0 then w.2.d else w.2.e)
  simp

theorem read_sample {m : Mask} (h : Stable m) : read (sample m) = m := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | n+5 => exact (stable_read _ n).trans ((ih (n+3) (by omega)).trans (h n).symm)

def fits : Label → Code → Bool
  | .I, (a, ⟨b, c, d, e⟩) => !(a || b || c || d || e)
  | .II, (_, ⟨b, c, d, e⟩) => !(b || c || d || e)
  | .III, (_, ⟨_, c, d, e⟩) => !(c || d || e)
  | .IV, (_, ⟨b, c, d, e⟩) => b == c && c == d && d == e
  | .V, (_, ⟨_, _, d, e⟩) => !(d || e)
  | .VI, (_, ⟨_, c, d, e⟩) => c == d && d == e
  | .VII, (_, ⟨b, c, d, e⟩) => b == d && c == e

private theorem test {R : Nat → Prop} (step : ∀ n, R (n+5) ↔ R (n+3)) :
    (∀ n, R n) ↔ R 0 ∧ R 1 ∧ R 2 ∧ R 3 ∧ R 4 := by
  constructor
  · exact fun f => ⟨f _, f _, f _, f _, f _⟩
  · rintro ⟨p, q, r, s, t⟩ n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => exact p
      | 1 => exact q
      | 2 => exact r
      | 3 => exact s
      | 4 => exact t
      | n+5 => exact (step n).mpr (ih _ (by omega))

theorem space_iff_fits (l : Label) {m : Mask} (h : Stable m) :
    space l m ↔ fits l (sample m) = true := by
  have z (k : Nat) := test (R := fun n => m (n+k) = false) (by
    intro n
    rw [show n+5+k=n+k+5 by omega, show n+3+k=n+k+3 by omega, h (n+k)])
  have eq (k j : Nat) := test (R := fun n => m (n+k) = m (n+j)) (by
    intro n
    rw [show n+5+k=n+k+5 by omega, show n+3+k=n+k+3 by omega,
        show n+5+j=n+j+5 by omega, show n+3+j=n+j+3 by omega, h (n+k), h (n+j)])
  have h5 : m 5 = m 3 := h 0
  have h6 : m 6 = m 4 := h 1
  have h7 : m 7 = m 3 := (h 2).trans h5
  cases l <;> simp only [space]
  · change (∀n, m (n+0) = false) ↔ _
    rw [z 0]
    simp [fits, sample, and_assoc]
  · rw [z 1]
    simp [fits, sample, h5]
    grind
  · rw [z 2]
    simp [fits, sample, h5, h6]
    grind
  · rw [eq 2 1]
    simp [fits, sample, h5, h6]
    grind
  · rw [z 3]
    simp [fits, sample, h5, h6, h7]
    grind
  · rw [eq 3 2]
    simp [fits, sample, h5, h6, h7]
    grind
  · rw [eq 3 1]
    simp [fits, sample, h5, h6, h7]
    grind

theorem space_read (l : Label) (x : Code) :
    space l (read x) ↔ fits l x = true := by
  simpa only [sample_read] using space_iff_fits l (stable_read x)

-- The suffix states, in chronological order. The last two bits repeat.
def nul : Tail := ⟨false, false, false, false⟩
def one : Tail := ⟨true, false, false, false⟩
def two : Tail := ⟨false, true, false, false⟩
def both : Tail := ⟨true, true, false, false⟩
def flat : Tail := ⟨true, true, true, true⟩
def late : Tail := ⟨false, true, true, true⟩
def odd : Tail := ⟨true, false, true, false⟩
def even : Tail := ⟨false, true, false, true⟩

def tails : Label → List Tail
  | .I | .II => [nul]
  | .III => [nul, one]
  | .IV => [nul, flat]
  | .V => [nul, one, two, both]
  | .VI => [nul, one, flat, late]
  | .VII => [nul, flat, odd, even]

def codes (l : Label) : List Code :=
  (tails l).map (false, ·) ++ (if l == .I then [] else (tails l).map (true, ·))

theorem mem_codes (l : Label) (x : Code) :
    x ∈ codes l ↔ fits l x = true := by
  rcases x with ⟨a, b, c, d, e⟩
  cases l <;> revert a b c d e <;> decide

theorem codes_iff {l : Label} (h : l ≠ .I) (a : Bool) (t : Tail) :
    (a, t) ∈ codes l ↔ t ∈ tails l := by
  cases a <;> simp [codes, h, beq_iff_eq]

theorem stable_add {m k : Mask} (h : Stable m) (g : Stable k) :
    Stable (add m k) := by
  intro n
  simp only [add, h n, g n]

theorem stable_shift {m : Mask} (h : Stable m) : Stable (shift m) := fun n => h (n+1)

theorem stable_clear {m : Mask} (h : Stable m) : Stable (prepend false (shift m)) :=
  fun n => h n

-- A distinguishing set of evaluations, one per independent suffix direction.
private def signature (l : Label) : List Bool :=
  [(true, nul), (false, one), (false, two), (false, flat), (false, odd)].map (fits l)

private theorem distinguish (l k : Label) (h : signature l = signature k) : l = k := by
  revert h
  cases l <;> cases k <;> decide

end Window
open Window

theorem space_injective {c d : Label} (h : ∀ m, space c m ↔ space d m) : c = d := by
  have hf : fits c = fits d := by
    funext w
    have e := h (read w)
    rw [space_read, space_read] at e
    exact Bool.eq_iff_iff.mpr e
  apply Window.distinguish
  unfold Window.signature
  rw [hf]

def masks (c : Label) : List Mask := (codes c).map read

def size : Label → Nat
  | .I => 1
  | .II => 2
  | .III | .IV => 4
  | .V | .VI | .VII => 8

theorem mem_masks (c : Label) (m : Mask) : m ∈ masks c ↔ space c m := by
  unfold masks
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (space_read _ _).mpr ((mem_codes _ _).mp hx)
  · intro hm
    have hs := space_stable hm
    exact ⟨sample m, (mem_codes _ _).mpr ((space_iff_fits c hs).mp hm), read_sample hs⟩

theorem masks_length (c : Label) : (masks c).length = size c := by
  unfold masks
  rw [List.length_map]
  cases c <;> decide

theorem masks_nodup (c : Label) : (masks c).Nodup := by
  have h : (codes c).Nodup := by cases c <;> decide
  apply h.map
  intro x y e
  intro g
  exact e (congrArg sample g)

namespace Window

def next (x : Tail) : Tail := ⟨x.c, x.d, x.e, x.d⟩
def plus (x y : Tail) : Tail := ⟨x.b ^^ y.b, x.c ^^ y.c, x.d ^^ y.d, x.e ^^ y.e⟩

def present (V : Mask → Prop) (t : Tail) := V (read (false, t))

variable {V : Mask → Prop}

theorem present_add (h : SpectrumLaws V) {t u : Tail}
    (ht : present V t) (hu : present V u) : present V (plus t u) := by
  have hs := stable_add (stable_read (false,t)) (stable_read (false,u))
  have e : read (false, plus t u) = add (read (false,t)) (read (false,u)) :=
    read_sample hs
  unfold present
  rw [e]
  exact h.add_mem ht hu

theorem present_next (h : SpectrumLaws V) {t : Tail}
    (ht : present V t) : present V (next t) := by
  have hs := stable_clear (stable_shift (stable_read (false,t)))
  have e : read (false, next t) =
      prepend false (shift (shift (read (false,t)))) := read_sample hs
  unfold present
  rw [e]
  exact h.clear_mem (h.shift_mem ht)

theorem free_bit (h : SpectrumLaws V) (hp : V pulse) (a : Bool) (t : Tail) :
    V (read (a,t)) ↔ present V t := by
  constructor
  · intro hv
    have e : read (false,t) = prepend false (shift (read (a,t))) :=
      read_sample (stable_clear (stable_read (a,t)))
    unfold present
    rw [e]
    exact h.clear_mem hv
  · intro ht
    cases a
    · exact ht
    · have e : read (true,t) = add pulse (read (false,t)) := by
        have hs : Stable pulse := by intro; rfl
        have hcode : sample (add pulse (read (false,t))) = (true,t) := by
          simp [sample,read,pulse,prepend,add,zero]
        rw [← hcode, read_sample (stable_add hs (stable_read _))]
      rw [e]
      exact h.add_mem hp ht

def possible := [nul, one, two, both, flat, late, odd, even]

theorem present_possible
    (bound : ∀ m, V m → space .V m ∨ space .VI m ∨ space .VII m)
    {t : Tail} (ht : present V t) : t ∈ possible := by
  have hf := bound _ ht
  simp only [space_read, ← mem_codes] at hf
  rw [codes_iff (by decide), codes_iff (by decide), codes_iff (by decide)] at hf
  simp only [tails, List.mem_cons, List.not_mem_nil,
    possible] at hf ⊢
  grind

end Window

namespace Window

/-- Identify the shift-closed subspace of allowed suffixes by its generators.
The two forbidden sums rule out precisely the mixed cases. -/
private theorem classify_states (P : Tail → Prop)
    (hn : P nul)
    (hf : ∀ {t}, P t → t ∈ possible)
    (hs : ∀ {t}, P t → P (next t))
    (ha : ∀ {t u}, P t → P u → P (plus t u)) :
    ∃ l : Label, l ≠ .I ∧ ∀ t, P t ↔ t ∈ tails l := by
  have one_two : P two → P one := fun h => hs h
  have both_two : P both ↔ P two :=
    ⟨fun h => ha h (hs h), fun h => ha h (hs h)⟩
  have delayed : P late ↔ P one ∧ P flat :=
    ⟨fun h => ⟨ha h (hs h), hs h⟩, fun h => ha h.1 h.2⟩
  have alt : P even ↔ P odd := ⟨fun h => hs h, fun h => hs h⟩
  have flat_odd : P odd → P flat := fun h => ha h (hs h)
  have mixed : P two → P flat → False :=
    fun x y => (by decide : plus two flat ∉ possible) (hf (ha x y))
  have mixed' : P one → P odd → False :=
    fun x y => (by decide : plus one odd ∉ possible) (hf (ha x y))
  clear ha hs
  simp only [possible, List.mem_cons, List.not_mem_nil, or_false] at hf
  by_cases ho : P odd
  · refine ⟨.VII, by decide, ?_⟩
    simp only [tails, List.mem_cons, List.not_mem_nil, or_false]
    grind
  by_cases ht : P two
  · refine ⟨.V, by decide, ?_⟩
    simp only [tails, List.mem_cons, List.not_mem_nil, or_false]
    grind
  by_cases h1 : P one
  · by_cases h2 : P flat
    · refine ⟨.VI, by decide, ?_⟩
      simp only [tails, List.mem_cons, List.not_mem_nil, or_false]
      grind
    · refine ⟨.III, by decide, ?_⟩
      simp only [tails, List.mem_cons, List.not_mem_nil, or_false]
      grind
  · by_cases h2 : P flat
    · refine ⟨.IV, by decide, ?_⟩
      simp only [tails, List.mem_cons, List.not_mem_nil, or_false]
      grind
    · refine ⟨.II, by decide, ?_⟩
      simp only [tails, List.mem_cons, List.not_mem_nil, or_false]
      grind

private theorem no_pulse {V : Mask → Prop} (h : SpectrumLaws V) (hp : ¬V pulse) :
    ∀ m, V m ↔ space .I m := by
  intro m
  constructor
  · intro hv
    have at_zero {k} (hk : V k) : k 0 = false := by
      cases he : k 0
      · rfl
      · apply False.elim ∘ hp
        have e : add k (prepend false (shift k)) = pulse := by
          funext n
          cases n <;> simp [add, shift, prepend, pulse, zero, he]
        rw [← e]
        exact h.add_mem hk (h.clear_mem hk)
    intro n
    induction n generalizing m with
    | zero => exact at_zero hv
    | succ n ih => exact ih _ (h.shift_mem hv)
  · intro hm
    have e : m = zero := funext hm
    exact e.symm ▸ h.zero_mem

private theorem complete {V : Mask → Prop} (h : SpectrumLaws V)
    (bound : ∀ m, V m → space .V m ∨ space .VI m ∨ space .VII m) :
    ∃ c : Label, ∀ m, V m ↔ space c m := by
  by_cases hp : V pulse
  · have hn : present V nul := by
      have hs : Stable zero := by intro; rfl
      have e : read (false,nul) = zero := read_sample hs
      unfold present
      rw [e]
      exact h.zero_mem
    obtain ⟨c,hc,hs⟩ := classify_states (present V) hn (present_possible bound)
      (present_next h) (present_add h)
    refine ⟨c, fun m => ?_⟩
    have all : V m → Stable m := by
      intro hm
      rcases bound m hm with hd|hd|hd <;> exact space_stable hd
    by_cases hm : Stable m
    · have e : ∀ w : Code, V (read w) ↔ space c (read w) := by
        rintro ⟨a,t⟩
        rw [free_bit h hp, hs t, space_read, ← mem_codes, codes_iff hc]
      simpa only [read_sample hm] using (e (sample m))
    · exact iff_of_false (fun h' => hm (all h')) (fun h' => hm (space_stable h'))
  · exact ⟨.I, no_pulse h hp⟩

end Window

/-- A per-mask bound suffices to classify a whole spectrum, with uniqueness. -/
theorem seven_of_mask_bound {V : Mask → Prop} (h : SpectrumLaws V)
    (bound : ∀ m, V m → space .V m ∨ space .VI m ∨ space .VII m) :
    ∃ c : Label, (∀ m, V m ↔ space c m) ∧
      ∀ d : Label, (∀ m, V m ↔ space d m) → d = c := by
  obtain ⟨c,hc⟩ := Window.complete h bound
  exact ⟨c,hc,fun _ hd => space_injective fun m => (hd m).symm.trans (hc m)⟩

/-- Conversely every one of the seven spaces satisfies the per-mask bound. -/
theorem space_bound {l : Label} {m : Mask} (hm : space l m) :
    space .V m ∨ space .VI m ∨ space .VII m := by
  cases l <;> simp only [space] at hm
  · exact Or.inl (fun n => hm (n+3))
  · exact Or.inl (fun n => hm (n+2))
  · exact Or.inl (fun n => hm (n+1))
  · exact Or.inr (Or.inl (fun n => hm (n+1)))
  · exact Or.inl hm
  · exact Or.inr (Or.inl hm)
  · exact Or.inr (Or.inr hm)

/-- The union has sixteen masks, counting the freely chosen first bit. -/
def allMasks : List Mask :=
  ((possible.map (false, ·)) ++ (possible.map (true, ·))).map read

theorem allMasks_length : allMasks.length = 16 := rfl

theorem allMasks_nodup : allMasks.Nodup := by
  have h : ((possible.map (false, ·)) ++ (possible.map (true, ·))).Nodup := by decide
  apply h.map
  exact fun _ _ ne eq => ne (congrArg sample eq)

private theorem tail_union (a : Bool) (t : Tail) :
    t ∈ possible ↔ space .V (read (a,t)) ∨ space .VI (read (a,t)) ∨
      space .VII (read (a,t)) := by
  simp only [space_read, ← mem_codes]
  rw [codes_iff (by decide), codes_iff (by decide), codes_iff (by decide)]
  simp only [tails, possible, List.mem_cons, List.not_mem_nil, or_false]
  grind

theorem mem_allMasks (m : Mask) : m ∈ allMasks ↔ ∃ l, space l m := by
  unfold allMasks
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a,t⟩,ht,rfl⟩
    have h : t ∈ possible := by
      cases a <;> simpa using ht
    rcases (tail_union a t).mp h with hv | hv | hv
    · exact ⟨.V,hv⟩
    · exact ⟨.VI,hv⟩
    · exact ⟨.VII,hv⟩
  · rintro ⟨l,hm⟩
    have e := read_sample (space_stable hm)
    refine ⟨sample m, ?_, e⟩
    have cover := space_bound hm
    rw [← e] at cover
    have h := (tail_union (sample m).1 (sample m).2).mpr cover
    generalize sample m = x at h ⊢
    rcases x with ⟨a,t⟩
    cases a <;> simpa using h

end ClockSpectra
