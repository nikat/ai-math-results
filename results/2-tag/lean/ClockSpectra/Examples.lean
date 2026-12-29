import ClockSpectra.Streams

/-! Sharpness of the seven mask spaces.

Except for the copying singleton and the erasing chain, every production
block in the chosen tables already acts as a translation. This gives an
upper bound on the suffix of every clock word, regardless of its length.
For the reverse inclusion, the first three bits determine a stream in each
space.
-/

namespace ClockSpectra
namespace Examples

variable {α : Type} {P : Table α} {m k : Mask}

/-- The suffix condition of a class, with a free initial bit. -/
private def suffix (c : Label) (u : Mask) : Prop := space c (prepend false u)

private theorem suffix_zero (c : Label) : suffix c zero := by
  cases c <;> simp [suffix, space, prepend, zero]
  intro n
  cases n <;> rfl

private theorem suffix_add (c : Label) (hm : suffix c m) (hk : suffix c k) :
    suffix c (add m k) := by
  cases c <;> simp only [suffix, space] at hm hk ⊢
  · intro n
    cases n with
    | zero => rfl
    | succ i =>
      change (m i ^^ k i) = false
      have a : m i = false := hm (i + 1)
      have b : k i = false := hk (i + 1)
      simp [a,b]
  all_goals
    intro i
    have a := hm i
    have b := hk i
    simp [prepend, add] at a b ⊢
    simp [a,b]

private theorem of_suffix {c : Label} (hc : c ≠ .I) (h : suffix c (shift m)) : space c m := by
  cases c <;> first | contradiction | exact h

private theorem prefix_unique {c : Label} (hm : space c m) (hk : space c k)
    (a : m 0 = k 0) (b : m 1 = k 1) (d : m 2 = k 2) : m = k := by
  funext t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    match t with
    | 0 => exact a
    | 1 => exact b
    | 2 => exact d
    | i+3 =>
      cases c <;> simp only [space] at hm hk
      · rw [hm (i+3), hk (i+3)]
      · rw [hm (i+2), hk (i+2)]
      · rw [hm (i+1), hk (i+1)]
      · rw [hm (i+1), hk (i+1)]; exact ih _ (by omega)
      · rw [hm i, hk i]
      · rw [hm i, hk i]; exact ih _ (by omega)
      · rw [hm i, hk i]; exact ih _ (by omega)

private def allowed : Label → Bool → Bool → Prop
  | .I, b, d => b = false ∧ d = false
  | .II, b, d => b = false ∧ d = false
  | .III, _, d => d = false
  | .IV, b, d => d = b
  | _, _, _ => True

private theorem allowed_of_space {c : Label} (h : space c m) : allowed c (m 1) (m 2) := by
  cases c <;> simp only [space] at h
  · exact ⟨h 1, h 2⟩
  · exact ⟨h 0, h 1⟩
  · exact h 0
  · exact h 0
  all_goals exact True.intro

private theorem step_back {w : List α} (a : Bool) (ha : parity w = a)
    (h : ∀ x, Realizes P (sweep P x w) m) : Realizes P w (prepend a m) := by
  exact realizes_iff.mpr ⟨ha,h⟩

private def oscillate (a b : Bool) : Mask
  | 0 => a
  | 1 => b
  | n+2 => oscillate a b n

private theorem cycle_path {w v : List α} (hw : ∀ x, sweep P x w = v)
    (hv : ∀ x, sweep P x v = w) (a b : Bool) (ha : parity w = a) (hb : parity v = b) :
    ∀ xs, (run P w xs).length ≤ w.length + v.length ∧
      parity (run P w xs) = oscillate a b xs.length
  | [] => ⟨Nat.le_add_right _ _, ha⟩
  | [x] => by
    simp only [run, hw]
    exact ⟨Nat.le_add_left _ _, hb⟩
  | x :: y :: xs => by
    simp only [run, hw, hv, List.length_cons, oscillate]
    exact cycle_path hw hv a b ha hb xs

private theorem cycle {w v : List α} (hw : ∀ x, sweep P x w = v)
    (hv : ∀ x, sweep P x v = w) (a b : Bool) (ha : parity w = a) (hb : parity v = b) :
    Realizes P w (oscillate a b) :=
  ⟨⟨_, fun xs => (cycle_path hw hv a b ha hb xs).1⟩,
    fun xs => (cycle_path hw hv a b ha hb xs).2⟩

private def ones : Mask := fun _ => true

private theorem fixed {w : List α} (hw : ∀ x, sweep P x w = w) (ha : parity w = true) :
    Realizes P w ones := by
  have he : ∀ xs, run P w xs = w := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [run,hw,ih]
  exact ⟨⟨w.length, fun xs => by rw [he]; exact Nat.le_refl _⟩, fun xs => by rw [he]; exact ha⟩

/-- Each stripe is a product of production blocks. If those blocks are
    known translations, the flip stream of the stripe is their XOR. -/
private theorem stripe {c : Label} {u : α → Mask}
    (h : ∀ i, Realizes P (P i) (u i)) (g : ∀ i, suffix c (u i))
    (w : List α) (x : Bool) : ∃ r, Realizes P (sweep P x w) r ∧ suffix c r := by
  induction w generalizing x with
  | nil => exact ⟨zero, realizes_nil P, suffix_zero c⟩
  | cons i w ih =>
    cases x
    · obtain ⟨r,hr,gr⟩ := ih true
      exact ⟨_, realizes_add (h i) hr, suffix_add c (g i) gr⟩
    · exact ih false

private theorem upper {c : Label} (hc : c ≠ .I) {u : α → Mask}
    (h : ∀ i, Realizes P (P i) (u i)) (g : ∀ i, suffix c (u i))
    (s : spectrum P m) : space c m := by
  obtain ⟨w,hw⟩ := s
  obtain ⟨r,hr,gr⟩ := stripe h g w false
  have e : r = shift m := by
    funext n
    have a := hr.2 (List.replicate n false)
    have b := (realizes_step hw false).2 (List.replicate n false)
    rw [List.length_replicate] at a b
    exact a.symm.trans b
  exact of_suffix hc (e ▸ gr)

private theorem erase (e : α) (he : P e = []) : Realizes P [e] pulse := by
  apply step_back true rfl
  intro x
  cases x <;> simp only [sweep, he, ↓reduceIte, List.nil_append] <;> exact realizes_nil P

private theorem doubled (i : α) (h : Realizes P (P i) m) :
    spectrum P (prepend false m) := by
  refine ⟨[i,i],step_back false (by simp) ?_⟩
  intro x
  cases x <;> simpa [sweep] using h

private def bit (a : Bool) (u : Mask) : Mask := fun n => a && u n

private theorem scale (a : Bool) (h : spectrum P m) : spectrum P (bit a m) := by
  cases a
  · exact spectrum_zero P
  · exact h

/-- A finite rank test, applied only to the two coordinates after the first bit.
    The semantic upper bound then forces all later bits. -/
private theorem certify (c : Label) (hc : c ≠ .I) (e : α) (he : P e = [])
    (u : α → Mask) (h : ∀ i, Realizes P (P i) (u i))
    (g : ∀ i, suffix c (u i)) (i j : α)
    (span : ∀ b d, allowed c b d → ∃ y z : Bool,
      ((y && u i 0) ^^ (z && u j 0)) = b ∧ ((y && u i 1) ^^ (z && u j 1)) = d) :
    HasClass P c := by
  intro m
  refine ⟨upper hc h g, ?_⟩
  intro hm
  obtain ⟨y,z,hy,hz⟩ := span _ _ (allowed_of_space hm)
  have hp : spectrum P pulse := ⟨_,erase e he⟩
  have r := spectrum_add (scale (m 0) hp)
    (spectrum_add (scale y (doubled i (h i))) (scale z (doubled j (h j))))
  have eq := prefix_unique (upper hc h g r) hm
    (by simp [bit,add,prepend,pulse])
    (by simpa [bit,add,prepend,pulse,zero] using hy)
    (by simpa [bit,add,prepend,pulse,zero] using hz)
  exact eq ▸ r

/-- A copied singleton has no nonzero mask. On all words, its two
    successor parities sum to the original parity. -/
def tableI : Table (Fin 1) := fun i => [i]

private theorem copy_parities (w : List (Fin 1)) :
    parity w = (parity (sweep tableI false w) ^^ parity (sweep tableI true w)) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [parity_cons,ih]
    change _ = (parity (i :: sweep tableI true w) ^^ parity (sweep tableI false w))
    rw [parity_cons]
    cases parity (sweep tableI true w) <;> cases parity (sweep tableI false w) <;> rfl

theorem classI : HasClass tableI .I := by
  intro m
  constructor
  · intro hm n
    induction n generalizing m with
    | zero =>
      obtain ⟨w,hw⟩ := hm
      have h := copy_parities w
      rw [show parity w = m 0 from hw.2 [],
        show parity (sweep tableI false w) = m 1 from hw.2 [false],
        show parity (sweep tableI true w) = m 1 from hw.2 [true], Bool.xor_self] at h
      exact h
    | succ n ih => exact ih _ (spectrum_shift hm)
  · intro hm
    have eq : m = zero := funext hm
    exact eq.symm ▸ spectrum_zero tableI

def tableII : Table (Fin 1) := fun _ => []

theorem classII : HasClass tableII .II := by
  refine certify .II (by decide) 0 rfl (fun _ => zero) ?_ ?_ 0 0 ?_
  · exact fun _ => realizes_nil tableII
  · exact fun _ => suffix_zero .II
  · simp only [allowed]; decide

def tableIII : Table (Fin 2)
  | 0 => [1]
  | 1 => []

theorem classIII : HasClass tableIII .III := by
  let u : Fin 2 → Mask := fun i => if i = 0 then pulse else zero
  refine certify .III (by decide) 1 rfl u ?_ ?_ 0 1 ?_
  · intro i
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · exact erase (P := tableIII) 1 rfl
    · exact realizes_nil tableIII
  · intro i
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · exact fun _ => rfl
    · exact suffix_zero .III
  · simp only [allowed]; decide

def tableIV : Table (Fin 2)
  | 0 => [0,0,1]
  | 1 => []

theorem classIV : HasClass tableIV .IV := by
  let u : Fin 2 → Mask := fun i => if i = 0 then ones else zero
  refine certify .IV (by decide) 1 rfl u ?_ ?_ 0 1 ?_
  · intro i
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · exact fixed (by intro x; cases x <;> rfl) (by decide)
    · exact realizes_nil tableIV
  · intro i
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · exact fun _ => rfl
    · exact suffix_zero .IV
  · simp only [allowed]; decide

def tableV : Table (Fin 3)
  | 0 => [1]
  | 1 => [2]
  | 2 => []

/-- In the chain, the token [1] by itself need not translate.
    Instead, every computation is empty after three sweeps. -/
private theorem chain_empty (w : List (Fin 3)) (x y z : Bool) :
    sweep tableV z (sweep tableV y (sweep tableV x w)) = [] := by
  induction w generalizing x y z with
  | nil => rfl
  | cons i w ih =>
    cases x
    · change sweep tableV z (sweep tableV y (tableV i ++ sweep tableV true w)) = []
      rw [sweep_append, sweep_append, ih, List.append_nil]
      rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl <;>
        cases y <;> cases z <;> rfl
    · exact ih false y z

private theorem chain_upper (hm : spectrum tableV m) : space .V m := by
  obtain ⟨w, hw⟩ := hm
  intro n
  have h := hw.2 (false :: false :: false :: List.replicate n false)
  rw [run, run, run, chain_empty, run_nil_word, parity_nil] at h
  simpa only [List.length_cons,List.length_replicate] using h.symm

theorem classV : HasClass tableV .V := by
  intro m
  refine ⟨chain_upper, fun hm => ?_⟩
  have h0 := erase (P := tableV) 2 rfl
  have h1 : Realizes tableV [1,1] (prepend false pulse) := by
    apply step_back false (by decide)
    intro x
    cases x <;> exact h0
  have h2 : Realizes tableV [0,0,0,0] (prepend false (prepend false pulse)) := by
    apply step_back false (by decide)
    intro x
    cases x <;> exact h1
  have r := spectrum_add (scale (m 0) (P := tableV) (m := pulse) ⟨_,h0⟩)
    (spectrum_add (scale (m 1) (m := prepend false pulse) ⟨_,h1⟩)
      (scale (m 2) (m := prepend false (prepend false pulse)) ⟨_,h2⟩))
  have eq := prefix_unique (chain_upper r) hm
    (by simp [bit,add,prepend,pulse])
    (by simp [bit,add,prepend,pulse,zero])
    (by simp [bit,add,prepend,pulse,zero])
  exact eq ▸ r

def tableVI : Table (Fin 3)
  | 0 => [0,0,2]
  | 1 => [2]
  | 2 => []

theorem classVI : HasClass tableVI .VI := by
  let u : Fin 3 → Mask := fun i => if i = 0 then ones else if i = 1 then pulse else zero
  refine certify .VI (by decide) 2 rfl u ?_ ?_ 0 1 ?_
  · intro i
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
    · exact fixed (by intro x; cases x <;> rfl) (by decide)
    · exact erase (P := tableVI) 2 rfl
    · exact realizes_nil tableVI
  · intro i
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
    · exact fun _ => rfl
    · exact fun _ => rfl
    · exact suffix_zero .VI
  · simp only [allowed]; decide

def tableVII : Table (Fin 3)
  | 0 => [1,1,2]
  | 1 => [0,0]
  | 2 => []

theorem classVII : HasClass tableVII .VII := by
  let u : Fin 3 → Mask := fun i =>
    if i = 0 then oscillate true false else if i = 1 then oscillate false true else zero
  have ha : ∀ x, sweep tableVII x (tableVII 0) = tableVII 1 := by intro x; cases x <;> rfl
  have hb : ∀ x, sweep tableVII x (tableVII 1) = tableVII 0 := by intro x; cases x <;> rfl
  refine certify .VII (by decide) 2 rfl u ?_ ?_ 0 1 ?_
  · intro i
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
    · exact cycle ha hb true false (by decide) (by decide)
    · exact cycle hb ha false true (by decide) (by decide)
    · exact realizes_nil tableVII
  · intro i
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
    · exact fun i => by change oscillate true false (i+2) = _; rw [oscillate]; rfl
    · exact fun i => by change oscillate false true (i+2) = _; rw [oscillate]; rfl
    · exact suffix_zero .VII
  · simp only [allowed]; decide

def letters : Label → Nat
  | .I | .II => 1
  | .III | .IV => 2
  | .V | .VI | .VII => 3

def representative : (c : Label) → Table (Fin (letters c))
  | .I => tableI
  | .II => tableII
  | .III => tableIII
  | .IV => tableIV
  | .V => tableV
  | .VI => tableVI
  | .VII => tableVII

/-- Exact equality on arbitrary infinite masks for all seven examples. -/
theorem sharpness (c : Label) : HasClass (representative c) c := by
  cases c
  · exact classI
  · exact classII
  · exact classIII
  · exact classIV
  · exact classV
  · exact classVI
  · exact classVII

/-- Extra letters duplicate the production of the first letter. -/
theorem sharpness_at (c : Label) (n : Nat) (h : letters c ≤ n) :
    ∃ P : Table (Fin n), HasClass P c := by
  have hp : 0 < letters c := by cases c <;> decide
  let g : Fin (letters c) → Fin n := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
  let f : Fin n → Fin (letters c) := fun i =>
    if hi : i.val < letters c then ⟨i.val, hi⟩ else ⟨0, hp⟩
  have hfg : ∀ i, f (g i) = i := by
    intro i
    simp [f,g,i.isLt]
  let Q : Table (Fin n) := fun i => (representative c (f i)).map g
  have hQ : ∀ i, (Q i).map f = representative c (f i) := by
    intro i
    simp [Q,List.map_map,Function.comp_def,hfg]
  refine ⟨Q, ?_⟩
  unfold HasClass
  rw [spectrum_retract f g hfg hQ]
  exact sharpness c

theorem sharpness_three (c : Label) : ∃ P : Table (Fin 3), HasClass P c :=
  sharpness_at c 3 (by cases c <;> decide)

end Examples
end ClockSpectra
