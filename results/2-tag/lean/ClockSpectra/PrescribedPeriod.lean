import ClockSpectra.Interleaving
import ClockSpectra.Characters
import ClockSpectra.Streams

/-!
# A table for every prescribed period

Put d = n + 1. On letters 0 to d use 0 ↦ ε, 1 ↦ d^(2^d) 0, i+1 ↦ i
for 1 ≤ i < d. A mask is realizable exactly when it repeats after its
first bit with period d. Its shortest length reads bits 0,…,d as a
binary integer, least significant bit first.

More generally the first d+1 levels of any binary tree automorphism
can be prescribed. They determine a unique infinite action here via
a + b, the first flip plus the shear. The optimal length follows from
the two stripe lengths, even when the prescribed flips depend on the input.
-/
namespace ClockSpectra.PrescribedPeriod

private abbrev A (n : Nat) := Fin (n+2)
private def letter (n i : Nat) : A n := ⟨min i (n+1),by omega⟩

def rules (n : Nat) : Table (Fin (n+2)) := fun i =>
  if i.val = 0 then [] else if i.val = 1 then
    List.replicate (2^(n+1)) (Fin.last (n+1)) ++ [0]
  else [⟨i.val-1,by omega⟩]

/-- Value of the first k bits in chronological, low-bit-first order. -/
def cost (m : Mask) : Nat → Nat
  | 0 => 0
  | k+1 => cost m k + 2^k * (m k).toNat

private theorem next_cost (m : Mask) (k : Nat) :
    cost m (k+1) = (m 0).toNat + 2 * cost (shift m) k := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    rw [cost,ih,cost,Nat.mul_add,Nat.pow_succ',Nat.mul_assoc]
    simp [shift,Nat.add_assoc]

variable {n : Nat} {w : List (A n)} {m : Mask}

private def row (n i : Nat) := (List.replicate (2^i) (letter n (i+1))).flatMap (rules n)
private def phase (n i : Nat) : Mask := fun j => decide (j % (n+1) = i)

/- A single cycle supplies the higher bits and bounds each letter. -/
private theorem row_zero (n : Nat) :
    row n 0 = List.replicate (2^(n+1)) (Fin.last (n+1)) ++ [0] := by
  simp [row,rules,letter,show 1 ≤ n+1 by omega]

private theorem rule_one (n : Nat) : rules n (letter n 1) = row n 0 := by
  simp [row]

private theorem rule_next {i : Nat} (hi : i < n) :
    rules n (letter n (i+2)) = [letter n (i+1)] := by
  simp [rules,letter,Nat.min_eq_left (show i+2 ≤ n+1 by omega),
    Nat.min_eq_left (show i+1 ≤ n+1 by omega)]

private theorem row_next {i : Nat} (hi : i < n) :
    row n (i+1) = List.replicate (2^(i+1)) (letter n (i+1)) := by
  have eq (k : Nat) : (List.replicate k (letter n (i+2))).flatMap (rules n) =
      List.replicate k (letter n (i+1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ,List.flatMap_cons,rule_next hi,ih,List.replicate_succ]; rfl
  exact eq _

private theorem copies {α : Type} (P : Table α) (i : α) (k : Nat) (x : Bool) :
    sweep P x (List.replicate (2*k) i) = (List.replicate k i).flatMap P := by
  induction k generalizing x with
  | zero => simp [sweep]
  | succ k ih =>
    rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ]
    cases x <;> simp only [sweep,ih,List.replicate_succ,List.flatMap_cons] <;> rfl

private theorem step_zero (n : Nat) (x : Bool) :
    sweep (rules n) x (row n 0) = row n n := by
  have last : Fin.last (n+1) = letter n (n+1) := by ext; simp [letter]
  rw [row_zero,sweep_append,Nat.pow_succ',copies,last]
  have empty (y : Bool) : sweep (rules n) y [0] = [] := by cases y <;> rfl
  rw [empty,List.append_nil]
  rfl

private theorem sweep_row {i : Nat} (hi : i < n) (x : Bool) :
    sweep (rules n) x (row n (i+1)) = row n i := by
  rw [row_next hi,Nat.pow_succ',copies]; rfl

private theorem cycle {i : Nat} (hi : i ≤ n) (xs : List Bool) :
    let v := run (rules n) (row n i) xs
    v.length ≤ 2^(n+1)+1 ∧ parity v = phase n i xs.length  := by
  induction xs generalizing i with
  | nil =>
    cases i with
    | zero => simp [run,row_zero,parity,phase,Nat.pow_succ]
    | succ i =>
      have lt := Nat.pow_le_pow_right (by decide : 0 < 2) hi
      simp [run,row_next (show i < n by omega),phase,parity,Nat.pow_succ] at *
      omega
  | cons x xs ih =>
    rw [run,List.length_cons]
    cases i with
    | zero =>
      rw [step_zero]
      simpa only [phase,Nat.succ_mod_succ_eq_zero_iff] using ih (Nat.le_refl n)
    | succ i =>
      have eq : (xs.length + 1) % (n+1) = i+1 ↔ xs.length % (n+1) = i := by
        have lt := Nat.mod_lt xs.length (show 0 < n+1 by omega)
        rw [← Nat.mod_add_mod]
        by_cases e : xs.length % (n+1) = n
        · rw [e,Nat.mod_self]; omega
        rw [Nat.mod_eq_of_lt (show xs.length % (n+1) + 1 < n+1 by omega)]
        omega
      rw [sweep_row (show i < n by omega)]
      simpa only [phase,eq] using ih (show i ≤ n by omega)

private theorem descend {i : Nat} (hi : i < n) (xs : List Bool) (e : i+1 ≤ xs.length) :
    run (rules n) [letter n (i+1)] xs = [] ∨
      ∃ ys, ys.length + (i+1) = xs.length ∧
        run (rules n) [letter n (i+1)] xs = run (rules n) (row n 0) ys := by
  induction i generalizing xs with
  | _ =>
    cases xs with
    | nil => simp at e
    | cons x xs =>
      cases x
      · rw [run]
        simp only [sweep,Bool.false_eq_true,↓reduceIte,List.append_nil]
        first
        | exact Or.inr ⟨xs,rfl,by rw [rule_one]⟩
        | rw [rule_next (by omega)]
          rename_i i ih
          simp only [List.length_cons] at *
          rcases ih (by omega) xs (by omega) with h | ⟨ys,h,r⟩
          · exact .inl h
          · exact .inr ⟨ys,by omega,r⟩
      · simp [run,sweep]

/-- A flip at each history describes one binary tree automorphism. -/
abbrev Flips := List Bool → Bool

def trace (w : List (Fin (n+2))) : Flips := fun xs => parity (run (rules n) w xs)

/-- Each flip more than d levels after the root is determined by an
    earlier flip and the shear there. At d = 1 the two equalities
    force both child flips to equal the parent flip. -/
def Continues (n : Nat) (f : Flips) : Prop :=
  ∀ (p : List Bool) (x : Bool) (ys : List Bool), ys.length = n+1 →
    f (p ++ x::ys) = (f (p++[x]) ^^
      (f (p++[x,false]) ^^ f (p++[x,true])))

private theorem parity_rule (i : A n) : parity (rules n i) = decide (i.val ≠ 0) := by
  simp only [rules]; split
  · simp_all
  rw [decide_eq_true (by assumption : i.val ≠ 0)]
  split <;> simp [parity,Nat.pow_succ]

private theorem last_token (i : A n) (xs : List Bool) (hx : xs.length = n+1) :
    parity (run (rules n) (rules n i) xs) =
      (parity (rules n i) ^^ shear (rules n) (rules n i)) := by
  obtain ⟨_|_|j,hi⟩ := i
  · simp [rules,shear,sweep]
  · have eq : (⟨1,hi⟩ : A n) = letter n 1 := by ext; simp [letter]
    rw [eq,rule_one,(cycle (Nat.zero_le n) xs).2]
    simp only [shear,step_zero,Bool.xor_self]
    simp [row_zero,phase,parity,hx,Nat.pow_succ]
  · have eq : (⟨j+2,hi⟩ : A n) = letter n (j+2) := by
      ext; simp [letter,Nat.min_eq_left (show j+2 ≤ n+1 by omega)]
    rw [eq,rule_next (by omega)]
    have e : parity (rules n (letter n (j+1))) = true := by
      rw [parity_rule]; simp [letter]
    have b : shear (rules n) [letter n (j+1)] = true := by simp [shear,sweep,e]
    rw [b]
    rcases descend (show j < n by omega) xs (by omega) with h | ⟨ys,hy,h⟩
    · rw [h]; rfl
    rw [h,(cycle (Nat.zero_le n) ys).2]
    simp [phase,Nat.mod_eq_of_lt (show ys.length < n+1 by omega),
      show ys.length ≠ 0 by omega,parity]

theorem trace_continues (v : List (A n)) : Continues n (trace v) := by
  intro p x ys hy
  induction p generalizing v with
  | cons b p ih => exact ih (sweep (rules n) b v)
  | nil =>
    change parity (run (rules n) (sweep (rules n) x v) ys) =
      (parity (sweep (rules n) x v) ^^ shear (rules n) (sweep (rules n) x v))
    rw [sweep_stripe]
    generalize stripe x v = u
    induction u generalizing ys with
    | nil => simp [shear,sweep]
    | cons i u ih =>
      rw [List.flatMap_cons,run_append,parity_append,last_token i ys hy,ih _ (by simpa using hy),
        parity_append,shear_append]
      exact (by decide : ∀ a b c d : Bool,
        ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

theorem determined {f g : Flips} (cf : Continues n f) (cg : Continues n g)
    (h : ∀ xs, xs.length < n+2 → f xs = g xs) : f = g := by
  funext xs
  induction e : xs.length using Nat.strongRecOn generalizing xs with
  | ind l rec' =>
    have ih (ys : List Bool) (hy : ys.length < xs.length) : f ys = g ys :=
      rec' _ (by omega) ys rfl
    by_cases small : xs.length < n+2
    · exact h _ small
    let p := xs.take (xs.length - (n+2))
    let q := xs.drop (xs.length - (n+2))
    have len : q.length = n+2 := by simp [q]; omega
    have split : xs = p ++ q := (List.take_append_drop _ _).symm
    obtain _ | ⟨x,ys⟩ := q
    · simp at len
    have hy : ys.length = n+1 := by simp at len; omega
    rw [split,cf p x ys hy,cg p x ys hy,ih (p++[x]) (by simp [split,hy])]
    by_cases hn : n = 0
    · subst n
      have eq (r : Flips) (hr : Continues 0 r) :
          (r (p++[x,false]) ^^ r (p++[x,true])) = false := by
        rw [(hr p x [false] rfl).trans (hr p x [true] rfl).symm,Bool.xor_self]
      rw [eq _ cf,eq _ cg]
    rw [ih (p++[x,false]) (by simp [split,hy]; omega),ih (p++[x,true]) (by simp [split,hy]; omega)]

/-- Every physical word is bounded. A single letter dies, descends to
a smaller letter or enters the finite cycle. -/
theorem bounded (v : List (A n)) : Bounded (rules n) v := by
  apply bounded_letters.mpr
  intro i hmem
  clear hmem
  refine ⟨2^(n+1)+1,fun xs => ?_⟩
  induction xs generalizing i with
  | nil => simp [run]
  | cons x xs ih =>
    cases x
    · simp only [run,sweep,Bool.false_eq_true,↓reduceIte,List.append_nil]
      by_cases hz : i.val = 0
      · simp [rules,hz]
      by_cases ho : i.val = 1
      · have e : i = letter n 1 := by ext; simp [ho,letter]
        rw [e,rule_one]
        exact (cycle (Nat.zero_le n) xs).1
      rw [rules,ite_eq_right hz,ite_eq_right ho]
      exact ih _
    · simp [run,sweep]

/-- Truncating a rule to d levels turns it into one lower letter, with
letter 0 deleted. -/
private def down (i : A n) : List (A n) := if i.val = 0 then [] else [⟨i.val-1,by omega⟩]

private theorem clip (i : A n) (xs : List Bool) (hx : xs.length < n+1) :
    trace (rules n i) xs = trace (down i) xs := by
  by_cases h : i.val = 1
  · have eq : i = letter n 1 := by ext; simp [h,letter]
    have d : down i = [0] := by simp [down,h]
    rw [d,eq,rule_one,trace,(cycle (Nat.zero_le n) xs).2,trace,phase,Nat.mod_eq_of_lt hx]
    cases xs with
    | nil => rfl
    | cons x xs => cases x <;> simp [run,sweep,rules]
  · rw [rules,down,ite_eq_right h]

private theorem pass (i : A n) (xs : List Bool) (hx : xs.length ≤ n+1) :
    feed (rules n) (rules n i) xs = feed (rules n) (down i) xs := by
  suffices aux : ∀ (v w : List (A n)) (ys : List Bool),
      (∀ zs, zs.length < ys.length → trace v zs = trace w zs) →
        feed (rules n) v ys = feed (rules n) w ys from
    aux _ _ xs (fun zs hz => clip i zs (by omega))
  intro v w ys
  induction ys generalizing v w with
  | nil => exact fun _ => rfl
  | cons x ys ih =>
    intro h
    have e : parity v = parity w := h [] (by simp)
    rw [feed,feed,e,ih _ _ (fun zs hz => h (x::zs) (by simpa))]

private theorem clipped (v : List (A n)) (xs : List Bool) (hx : xs.length < n+1) :
    trace (v.flatMap (rules n)) xs = trace (v.flatMap down) xs := by
  induction v generalizing xs with
  | nil => rfl
  | cons i v ih =>
    unfold trace at *
    have e := clip i xs hx
    unfold trace at e
    rw [List.flatMap_cons,List.flatMap_cons,run_append,run_append,parity_append,parity_append,
      e,pass i xs (Nat.le_of_lt hx),ih _ (by simpa using hx)]

private theorem shrinks (v : List (A n)) : (v.flatMap down).length ≤ v.length := by
  induction v with
  | nil => simp
  | cons i v ih => rw [List.flatMap_cons,List.length_append,down]; split <;> simp only [List.length_nil,List.length_cons] <;> omega

private theorem lift_stripe {k : Nat} (hk : k ≤ n+1) (u : List (A n))
    (hu : ∀ i ∈ u, i.val < k) {l : Nat} (hl : u.length ≤ l) :
    ∃ v : List (A n), v.length = l ∧ v.flatMap down = u ∧ ∀ i ∈ v, i.val < k+1 := by
  induction l generalizing u with
  | zero =>
    have := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    exact ⟨[],rfl,by simp [this]⟩
  | succ l ih =>
    cases u with
    | nil =>
      obtain ⟨v,hv,he,hb⟩ := ih [] (by simp) (by simp)
      exact ⟨0::v,by simp [hv],by simpa [down] using he,List.forall_mem_cons.mpr ⟨by simp,hb⟩⟩
    | cons i u =>
      rw [List.forall_mem_cons] at hu
      obtain ⟨v,hv,he,hb⟩ := ih u hu.2 (Nat.le_of_succ_le_succ hl)
      let j := letter n (i.val+1)
      have hj : j.val = i.val+1 := Nat.min_eq_left (by omega)
      have eq : down j = [i] := by simp [down,hj]
      exact ⟨j::v,by simp [hv],by simp [eq,he],List.forall_mem_cons.mpr ⟨by omega,hb⟩⟩

private theorem in_stripe (v : List (A n)) (i) (hi : i ∈ v) :
    i ∈ stripe false v ∨ i ∈ stripe true v := by
  induction v with
  | nil => contradiction
  | cons a u ih =>
    rw [List.mem_cons] at hi
    simp only [stripe,Bool.false_eq_true,↓reduceIte,List.mem_cons]
    rcases hi with h | h
    · exact .inl (.inl h)
    · rcases ih h with b | b
      · exact .inr b
      · exact .inl (.inr b)

def branch (f : Flips) (x : Bool) : Flips := fun p => f (x::p)

/-- Minimum cost of prescribing the first r levels of a binary tree action.
The stripe starting at 0 gets one extra place if the first flip is 1. -/
def price : Nat → Flips → Nat
  | 0, _ => 0
  | k+1, f =>
      let a := (f []).toNat
      2 * max (price k (branch f false) - a) (price k (branch f true)) + a

def Fits (v : List (Fin (n+2))) (f : Flips) (k : Nat) :=
  ∀ xs, xs.length < k → trace v xs = f xs

private theorem cheap (v : List (A n)) (f : Flips) {k : Nat} (hk : k ≤ n+2)
    (h : Fits v f k) : price k f ≤ v.length := by
  induction k generalizing v f with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have sub (x : Bool) : price k (branch f x) ≤ (stripe x v).length := by
      apply Nat.le_trans _ (shrinks (stripe x v))
      apply ih _ _ (by omega)
      intro xs hx
      rw [← clipped _ _ (by omega),← sweep_stripe]
      exact h (x::xs) (by simpa)
    obtain ⟨a,b⟩ := stripe_lengths v
    have lo := sub false
    have hi := sub true
    have root : parity v = f [] := h [] (by simp)
    rw [price]
    cases e : f [] <;> simp [e,parity] at root ⊢ <;> omega

private theorem achieve (f : Flips) {k : Nat} (hk : k ≤ n+2) :
    ∃ v : List (A n), v.length = price k f ∧ Fits v f k ∧ ∀ i ∈ v, i.val < k := by
  induction k generalizing f with
  | zero => exact ⟨[],rfl,fun p hp => by omega,by simp⟩
  | succ k ih =>
    let a := f []
    let j := max (price k (branch f false) - a.toNat) (price k (branch f true))
    obtain ⟨u,eu,hu,bu⟩ := ih (branch f false) (by omega)
    obtain ⟨v,ev,hv,bv⟩ := ih (branch f true) (by omega)
    obtain ⟨p,ep,hp,bp⟩ := lift_stripe (by omega) u bu (l := j+a.toNat) (by unfold j; omega)
    obtain ⟨q,eq,hq,bq⟩ := lift_stripe (by omega) v bv (l := j) (by unfold j; omega)
    obtain ⟨w,s,t,len⟩ := interleave_stripes a p q (by omega)
    rw [eq] at len
    refine ⟨w,len,?_,?_⟩
    · rintro (_|⟨x,xs⟩) hx
      · change parity w = a
        cases e : a <;> simp [parity,e] at len ⊢ <;> omega
      · simp only [List.length_cons] at hx
        change trace (sweep (rules n) x w) xs = f (x::xs)
        rw [sweep_stripe,clipped _ _ (by omega)]
        cases x
        · rw [s,hp]; exact hu _ (by omega)
        · rw [t,hq]; exact hv _ (by omega)
    · intro i hi
      rcases in_stripe w i hi with h | h
      · exact bp i (s ▸ h)
      · exact bq i (t ▸ h)

/-- Every root-preserving automorphism of the first n+2 levels occurs
on a bounded word. The recurrence gives the least possible length. -/
theorem prefix_minimum (n : Nat) (f : Flips) {k} (hk : k ≤ n+2) :
    Minimum (fun l => ∃ v : List (Fin (n+2)), v.length = l ∧ Bounded (rules n) v ∧ Fits v f k)
      (price k f) := by
  obtain ⟨v,eq,h,_⟩ := achieve f hk
  exact ⟨⟨v,eq,bounded _,h⟩,by rintro _ ⟨u,rfl,_,hu⟩; exact cheap u f hk hu⟩

/-- All stream actions, with no translation assumption, and all their
possible lengths. -/
theorem action_length_iff (n : Nat) (f : Flips) (l : Nat) :
    (∃ w : List (Fin (n+2)), w.length = l ∧ Bounded (rules n) w ∧ trace w = f) ↔
      Continues n f ∧ ∃ j, l = price (n+2) f + 2*j := by
  constructor
  · rintro ⟨w,rfl,_,rfl⟩
    have lo := cheap w (trace w) (Nat.le_refl _) (by intro xs _; rfl)
    refine ⟨trace_continues w,(w.length - price (n+2) (trace w)) / 2,?_⟩
    have e : trace w [] = parity w := rfl
    rw [price] at lo ⊢
    simp only [e]
    cases a : parity w <;> simp [e,a] at lo ⊢ <;> simp [parity] at a <;> omega
  · rintro ⟨cf,j,rfl⟩
    induction j with
    | zero =>
      obtain ⟨w,le,_,h⟩ := (prefix_minimum n f (Nat.le_refl _)).1
      exact ⟨w,by simpa using le,bounded w,determined (trace_continues w) cf h⟩
    | succ j ih =>
      obtain ⟨w,le,_,hw⟩ := ih
      refine ⟨0::0::w,by simp; omega,bounded _,?_⟩
      rw [← hw]
      funext xs
      cases xs with
      | nil => simp [trace,run]
      | cons x xs => cases x <;> rfl

private def levels (m : Mask) : Flips := fun xs => m xs.length

private theorem level_price (m : Mask) (k) : price k (levels m) = cost m k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    have e (x : Bool) : branch (levels m) x = levels (shift m) := rfl
    rw [price,next_cost]
    simp only [e,ih,levels,List.length_nil]
    omega

private theorem periods (m : Mask) :
    Continues n (levels m) ↔ ∀ j, m (j+1+(n+1)) = m (j+1) := by
  constructor
  · intro h j
    simpa [levels,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      h (List.replicate j false) false (List.replicate (n+1) false) List.length_replicate
  · intro h p x ys hy
    simpa [levels,hy,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h p.length

theorem length_iff (n : Nat) (m : Mask) (k : Nat) :
    ProgramLength (rules n) m k ↔
      (∀ j, m (j+1+(n+1)) = m (j+1)) ∧ ∃ r, k = cost m (n+2) + 2*r := by
  have h := action_length_iff n (levels m) k
  rw [level_price,periods] at h
  rw [← h]
  simp only [ProgramLength,Realizes,Translates,funext_iff,levels,trace]

/-- The first n+2 mask bits read from least to most significant give
the exact program length. -/
theorem minimum_length (h : ∀ j, m (j+1+(n+1)) = m (j+1)) :
    Minimum (ProgramLength (rules n) m) (cost m (n+2)) := by
  refine ⟨(length_iff ..).mpr ⟨h,0,by simp⟩,fun k hk => ?_⟩
  obtain ⟨_,r,rfl⟩ := (length_iff ..).mp hk
  omega

theorem spectrum_iff (n : Nat) (m : Mask) :
    spectrum (rules n) m ↔ ∀ j, m (j+1+(n+1)) = m (j+1) := by
  rw [spectrum_iff_length]
  exact ⟨by rintro ⟨_,h⟩; exact ((length_iff ..).mp h).1,fun h => ⟨_,(minimum_length h).1⟩⟩

end ClockSpectra.PrescribedPeriod
