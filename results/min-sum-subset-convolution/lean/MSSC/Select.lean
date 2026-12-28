import MSSC.Primes
import MSSC.Pipeline

/-! Deterministic choice of a filter coordinate by a weighted score. The
common multiple of all moduli occurs only in the averaging proof. -/
namespace MSSC.Select
open Filter
abbrev Choice := Nat × Nat

structure Event where
  x : Int
  y : Int
  z : Int
  weight : Nat

def Small (B : Nat) (u : Event) : Prop :=
  u.x + u.y - u.z ≠ 0 ∧ (u.x + u.y - u.z).natAbs < 2^B

def hit (p : Nat) (c : Choice) (u : Event) : Bool :=
  decide (Pass p c.1 c.2 u.x u.y u.z)

def total (xs : List Event) := (xs.map Event.weight).sum
def score (p : Nat) (xs : List Event) (c : Choice) := total (xs.filter (hit p c))

private def takeRange (f : Nat → Bool) (s : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | _+1, 0 => []
  | n+1, k+1 => if f s then s :: takeRange f (s+1) n k
                 else takeRange f (s+1) n (k+1)

private theorem takeRange_eq (f : Nat → Bool) (s n k : Nat) :
    takeRange f s n k = ((List.range' s n).filter f).take k := by
  induction n generalizing s k with
  | zero => simp [takeRange]
  | succ n ih =>
    cases k with
    | zero => simp [takeRange]
    | succ k => cases h : f s <;> simp [takeRange, List.range'_succ, h, ih]

/-- Stop scanning integers as soon as the required number of primes is found. -/
def firstPrimes (p B : Nat) :=
  takeRange (fun q => decide (p ≤ q) && primeTest q) 0 (64*(B*p)^2+1) (B*p)

theorem firstPrimes_eq (p B : Nat) : firstPrimes p B = primeList p B := by
  rw [firstPrimes, takeRange_eq, primeList, primePool, primesThrough,
    List.filter_filter, List.range_eq_range']

def choices (p B : Nat) : List Choice :=
  (firstPrimes p B).flatMap fun q => (List.range q).map (Prod.mk q)

theorem choice_mem {p B : Nat} {c : Choice} :
    c ∈ choices p B ↔ c.1 ∈ primeList p B ∧ c.2 < c.1 := by
  rcases c with ⟨q,a⟩
  simp [choices, firstPrimes_eq]

theorem count_choices (p B : Nat) : (choices p B).length ≤ 64*(B*p)^3 := by
  have aux (qs : List Nat) :
      (qs.flatMap (fun q => (List.range q).map (Prod.mk q))).length = qs.sum := by
    induction qs with
    | nil => rfl
    | cons a qs ih => simp [ih]
  rw [choices, firstPrimes_eq, aux]
  exact multiplierTrials _ _

/-- The list of candidates uses each (modulus,multiplier) once. -/
def best (f : Choice → Nat) (cs : List Choice) : Choice :=
  match cs with
  | [] => (1,0)
  | a :: as => as.foldl (fun i j => if f j < f i then j else i) a

theorem best_spec (f : Choice → Nat) (cs : List Choice) (ne : cs ≠ []) :
    best f cs ∈ cs ∧ ∀ c ∈ cs, f (best f cs) ≤ f c := by
  match cs with
  | [] => contradiction
  | a :: as =>
    simp only [best]
    induction as generalizing a with
    | nil => simp
    | cons b bs ih =>
      rw [List.foldl_cons]
      have h := ih (if f b < f a then b else a) (by simp)
      simp only [List.mem_cons] at *
      split at * <;> grind

private def mass (qs : List Nat) (D : Nat) (f : Choice → Nat) :=
  (qs.map fun q => (D / q) * ((List.range q).map (fun a => f (q,a))).sum).sum

private theorem sum_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun i => f i + g i).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem mass_add (qs : List Nat) (D : Nat) (f g : Choice → Nat) :
    mass qs D (fun c => f c + g c) = mass qs D f + mass qs D g := by
  unfold mass
  simp only [sum_add, Nat.mul_add]

private theorem sum_hits (q p : Nat) (u : Event) :
    ((List.range q).map (fun a => if hit p (q,a) u then u.weight else 0)).sum =
      (passingMultipliers p q u.x u.y u.z).length * u.weight := by
  simp only [passingMultipliers, Int.toNat_natCast, hit]
  induction List.range q with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, List.filter_cons, ih]
    split <;> simp [*, Nat.add_mul, Nat.add_comm]

private theorem mass_one (qs : List Nat) (D p : Nat) (u : Event) :
    mass qs D (fun c => if hit p c u then u.weight else 0) =
      passMass p D u.x u.y u.z qs * u.weight := by
  unfold mass passMass
  induction qs with
  | nil => simp
  | cons a qs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, sum_hits, Nat.add_mul, Nat.mul_assoc]


private theorem mass_bound (p B : Nat) (hp : 0 < p) (xs : List Event)
    (valid : ∀ u ∈ xs, Small B u) :
    let qs := primeList p B
    p * mass qs qs.prod (score p xs) ≤ 6 * (qs.prod * qs.length) * total xs := by
  induction xs with
  | nil =>
    have zero {α : Type} (l : List α) : (l.map (fun _ => (0:Nat))).sum = 0 := by
      induction l <;> simp_all
    simp [mass, score, total, zero]
  | cons u xs ih =>
    obtain ⟨nz,bd⟩ := valid u List.mem_cons_self
    have one := (generatedPrimeBound hp nz bd).2
    have tail := ih (fun a ha => valid a (by simp [ha]))
    have eq : score p (u :: xs) =
        fun c => (if hit p c u then u.weight else 0) + score p xs c := by
      funext c
      simp only [score, total, List.filter_cons]
      split <;> simp
    have sum : total (u :: xs) = u.weight + total xs := rfl
    dsimp only
    rw [eq, mass_add, mass_one, Nat.mul_add, ← Nat.mul_assoc p, sum,
      Nat.mul_add _ u.weight]
    exact Nat.add_le_add (Nat.mul_le_mul_right u.weight one) tail

private theorem lower_sum {α : Type} (xs : List α) (f : α → Nat) (k : Nat)
    (h : ∀ a ∈ xs, k ≤ f a) :
    k * xs.length ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private theorem lower_mass (qs : List Nat) (f : Choice → Nat) (k : Nat)
    (h : ∀ q ∈ qs, ∀ a < q, k ≤ f (q,a)) :
    k * (qs.prod * qs.length) ≤ mass qs qs.prod f := by
  rw [← Nat.mul_assoc]
  apply lower_sum
  intro q hq
  have dv : q ∣ qs.prod := by
    obtain ⟨l, r, he⟩ := List.append_of_mem hq
    rw [he, List.prod_append, List.prod_cons]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _
  have lo := lower_sum (List.range q) (fun a => f (q,a)) k
    (fun a ha => h q hq a (List.mem_range.mp ha))
  rw [List.length_range] at lo
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ lo)
  rw [Nat.mul_left_comm, Nat.div_mul_cancel dv]
  exact Nat.le_refl _

def pick (p B : Nat) (xs : List Event) := best (score p xs) (choices p B)

theorem pick_spec (p B : Nat) (hp : 0 < p) (hb : 0 < B) (xs : List Event)
    (valid : ∀ u ∈ xs, Small B u) :
    pick p B xs ∈ choices p B ∧ p * score p xs (pick p B xs) ≤ 6 * total xs := by
  let qs := primeList p B
  have len : 0 < qs.length := by
    rw [show qs.length = B*p from (primeSupply p B).1]
    exact Nat.mul_pos hb hp
  have pos : ∀ q ∈ qs, 0 < q := fun q h =>
    Nat.lt_of_lt_of_le hp ((primeSupply p B).2.2 q h).2.1
  have nonempty : choices p B ≠ [] := by
    have q := List.getElem_mem len
    have h : (qs[0],0) ∈ choices p B := choice_mem.mpr ⟨q, pos _ q⟩
    intro he
    rw [he] at h
    contradiction
  obtain ⟨mem,opt⟩ := best_spec (score p xs) (choices p B) nonempty
  refine ⟨mem, ?_⟩
  have prod : ∀ l : List Nat, (∀ q ∈ l, 0 < q) → 0 < l.prod := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      intro h
      exact Nat.mul_pos (h q (by simp)) (ih (fun a ha => h a (by simp [ha])))
  have lo := lower_mass qs (score p xs) (score p xs (pick p B xs))
    (fun q hq a ha => opt (q,a) (choice_mem.mpr ⟨hq,ha⟩))
  have hi := Nat.le_trans (Nat.mul_le_mul_left p lo) (mass_bound p B hp xs valid)
  rw [← Nat.mul_assoc, Nat.mul_right_comm 6] at hi
  exact Nat.le_of_mul_le_mul_right hi (Nat.mul_pos (prod qs pos) len)


/-- Adding trial-independent counts and rejecting trials above a cap cannot
spoil the bound if every rejected trial violates it. A caller may use this
with the full counts, without identifying the successful zero terms. -/
theorem bounded_minimizer (p B : Nat) (hp : 0 < p) (hb : 0 < B)
    (xs : List Event) (valid : ∀ u ∈ xs, Small B u)
    (visible : Choice → Nat) (constant : Nat) (done : Choice → Prop) (winner : Choice)
    (complete : ∀ c ∈ choices p B, p * score p xs c ≤ 6 * total xs → done c)
    (offset : ∀ c ∈ choices p B, done c → visible c = score p xs c + constant)
    (mem : winner ∈ choices p B) (finished : done winner)
    (optimal : ∀ c ∈ choices p B, done c → visible winner ≤ visible c) :
    p * score p xs winner ≤ 6 * total xs := by
  obtain ⟨hm,cap⟩ := pick_spec p B hp hb xs valid
  have ok := complete _ hm cap
  have cmp := optimal _ hm ok
  rw [offset _ mem finished, offset _ hm ok] at cmp
  exact Nat.le_trans (Nat.mul_le_mul_left p (Nat.le_of_add_le_add_right cmp)) cap

/-- A list of positive or zero integer weights can encode the normalized
counts after clearing denominators. Only surviving events are retained. -/
def reduce (B : Nat) (xs : List Event) : List Nat → List Event
  | [] => xs
  | b :: bs =>
    let p := 8 * 2^b
    reduce B (xs.filter (hit p (pick p B xs))) bs

theorem reduce_cap (B : Nat) (hb : 0 < B) (xs : List Event)
    (valid : ∀ u ∈ xs, Small B u) (bits : List Nat) :
    2^bits.sum * total (reduce B xs bits) ≤ total xs := by
  induction bits generalizing xs with
  | nil => simp [reduce]
  | cons b bs ih =>
    let p := 8 * 2^b
    have hp : 0 < p := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    let ys := xs.filter (hit p (pick p B xs))
    have single : 8 * 2^b * total ys ≤ 6 * total xs := (pick_spec p _ hp hb _ valid).2
    rw [Nat.mul_assoc] at single
    have tail := ih ys (fun u hu => valid _ (List.mem_filter.mp hu).1)
    rw [List.sum_cons, Nat.pow_add, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ tail) (by omega)

end MSSC.Select
