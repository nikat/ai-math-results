import ClockSpectra.SectionLaw
import ClockSpectra.Rigidity
import ClockSpectra.Restricted

/-!
# Four labels forced by the primitive section law

Give a shear weight one, a nonidentity two-bit translation weight two,
and the identity weight zero. At maximum mass each nontrivial stripe
has weight exactly two. Its positive letters all have the next label
in the three-cycle. An odd production forces the fourth label.
-/
namespace ClockSpectra
namespace Primitive
variable {α : Type} {P : Table α} {t : Bool}

def fee (a b c : Bool) : Nat := if b then 1 else if a || c then 2 else 0
def cost (P : Table α) (i : α) := fee (parity (P i)) (shear P (P i)) (second P (P i))

def tag (a b c : Bool) := if b then (false,true) else (a,c)
def label (P : Table α) (i : α) := tag (parity (P i)) (shear P (P i)) (second P (P i))
abbrev rotate := Flat.update true true

theorem zero_iff (P : Table α) (i : α) :
    cost P i = 0 ↔ label P i = (false,false) :=
  (by decide : ∀ a b c, fee a b c = 0 ↔ tag a b c = (false,false)) _ _ _

/-- The weight is subadditive on the two-bit action. -/
theorem lower (P : Table α) (u : List α) :
    fee (parity (u.flatMap P)) (shear P (u.flatMap P)) (second P (u.flatMap P)) ≤
      mass (cost P) u := by
  have sub : ∀ a b c d e f : Bool,
      fee (a ^^ d) (b ^^ e) (c ^^ f ^^ (a && e)) ≤ fee a b c + fee d e f := by decide
  induction u with
  | nil => exact Nat.le_refl 0
  | cons i u ih =>
    rw [List.flatMap_cons,parity_append,shear_append,second_mul,mass_cons]
    exact Nat.le_trans (sub _ _ _ _ _ _) (Nat.add_le_add_left ih _)

/-- The primitive quadratic is the case r = s = 1. The two invertible
    laws share their quantitative estimate. -/
abbrev Shape (P : Table α) (t : Bool) := SectionLaw P true true t

def target (s a b c t x : Bool) : Bool × Bool :=
  let y := c ^^ (x && b)
  (y, (s && y) ^^ a ^^ (t && b))

theorem child_sig {s : Bool} (g : SectionLaw P true s t) (i : α) (x : Bool) :
    Flat.sig P (sweep P x (P i)) =
      target s (parity (P i)) (shear P (P i)) (second P (P i)) t x := by
  have root : parity (sweep P x (P i)) = (second P (P i) ^^ (x && shear P (P i))) := by
    cases x <;> simp [second,shear]
  rw [Flat.sig,g.next,root]
  rfl

def charge (z : Bool × Bool) := fee z.1 false z.2

/-- Double counting. Equality also forces the common first flip of all marks
    and equality of both stripe bounds separately. -/
theorem balance {s : Bool} (g : SectionLaw P true s t) (i : α) :
    2 * cost P i ≤ mass (cost P) (P i) ∧
    (mass (cost P) (P i) = 2 * cost P i →
      (shear P (P i) = true → parity (P i) = t) ∧
      ∀ x, mass (cost P) (stripe x (P i)) = charge (Flat.sig P (sweep P x (P i)))) := by
  have compare : ∀ a b c t k,
      let s := charge (target k a b c t false) + charge (target k a b c t true)
      2 * fee a b c ≤ s ∧ (s = 2 * fee a b c → b = true → a = t) := by decide
  have side (x) : charge (Flat.sig P (sweep P x (P i))) ≤ mass (cost P) (stripe x (P i)) := by
    have h := lower P (stripe x (P i))
    rw [← sweep_stripe,g.flat] at h
    exact h
  have p := compare (parity (P i)) (shear P (P i)) (second P (P i)) t s
  dsimp only at p
  rw [← child_sig g, ← child_sig g] at p
  have l := side false
  have r := side true
  rw [← stripe_mass,cost]
  exact ⟨by omega,fun h => ⟨p.2 (by omega),fun x => by cases x <;> omega⟩⟩

theorem positive {w : List α} (h : 0 < mass (cost P) w) :
    ∃ i ∈ w, 0 < cost P i := mass_positive h

private theorem trivial {u : List α} (hu : mass (cost P) u = 0) :
    parity (u.flatMap P) = false ∧ shear P (u.flatMap P) = false ∧
      second P (u.flatMap P) = false :=
  (by decide : ∀ a b c, fee a b c ≤ 0 → a = false ∧ b = false ∧ c = false)
    _ _ _ (hu ▸ lower P u)

private theorem small (u : List α) (hm : mass (cost P) u ≤ 1)
    (hs : ∀ i ∈ u, shear P (P i) = true → parity (P i) = t) :
    parity (u.flatMap P) = (t && shear P (u.flatMap P)) := by
  induction u with
  | nil => simp [shear,sweep]
  | cons i u ih =>
    rw [mass_cons] at hm
    rw [List.forall_mem_cons] at hs
    have hi : parity (P i) = (t && shear P (P i)) :=
      (by decide : ∀ a b c t, fee a b c ≤ 1 → (b = true → a = t) → a = (t && b))
        _ _ (second P (P i)) _ (Nat.le_trans (Nat.le_add_right _ _) hm) hs.1
    rw [List.flatMap_cons,parity_append,shear_append,hi,ih (by omega) hs.2,
      Bool.and_xor_distrib_left]

/-- In a nontrivial stripe of weight two the positive factors are either
    one translation or two marks. The latter can only produce the pair 01. -/
theorem stripe_label {u : List α} (hm : mass (cost P) u = 2)
    (hs : ∀ i ∈ u, shear P (P i) = true → parity (P i) = t)
    (hb : shear P (u.flatMap P) = false) (hn : Flat.sig P (u.flatMap P) ≠ (false,false))
    {j : α} (hj : j ∈ u) (hp : 0 < cost P j) :
    label P j = Flat.sig P (u.flatMap P) ∧
    (parity (u.flatMap P) = true → (∀ j ∈ u, cost P j ≠ 0) → u.length = 1) := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hj
  rw [mass_append,mass_cons] at hm
  rw [List.forall_mem_append,List.forall_mem_cons] at hs
  cases b : shear P (P j)
  · have hj : cost P j = 2 := by
      exact (by decide : ∀ a b c, b = false → 0 < fee a b c → fee a b c = 2) _ _ _ b hp
    have hl : mass (cost P) l = 0 := by omega
    have hr : mass (cost P) r = 0 := by omega
    obtain ⟨al,bl,cl⟩ := trivial hl
    obtain ⟨ar,br,cr⟩ := trivial hr
    refine ⟨?_,fun _ hall => ?_⟩
    · simp [label,tag,b,Flat.sig,parity_append,second_mul,shear_append,al,cl,ar,br,cr]
    · have empty (v : List α) (hv : mass (cost P) v = 0)
          (hv' : ∀ i ∈ v, cost P i ≠ 0) : v = [] := by
        cases v with
        | nil => rfl
        | cons i v =>
          simp only [mass_cons,Nat.add_eq_zero_iff] at hv
          exact (hv' _ (by simp) hv.1).elim
      rw [List.forall_mem_append,List.forall_mem_cons] at hall
      simp [empty l hl hall.1,empty r hr hall.2.2]
  · have al := small l (P := P) (by omega) hs.1
    have ar := small r (P := P) (by omega) hs.2.2
    have a : parity ((l ++ j :: r).flatMap P) = false := by
      rw [List.flatMap_append,List.flatMap_cons,shear_append,shear_append,b] at hb
      rw [List.flatMap_append,List.flatMap_cons,parity_append,parity_append,al,ar,hs.2.1 b]
      exact (by decide : ∀ l r t : Bool, (l ^^ (true ^^ r)) = false →
        ((t && l) ^^ (t ^^ (t && r))) = false) _ _ _ hb
    refine ⟨?_,by rw [a]; simp⟩
    rw [Flat.sig,a] at hn
    rw [label,tag,b,Flat.sig,a]
    exact (by decide : ∀ c : Bool,
      (false,c) ≠ (false,false) → (false,true) = (false,c)) _ hn

private theorem rotate_ne (s : Bool) (z : Bool × Bool) (h : z ≠ (false,false)) :
    Flat.update true s z ≠ (false,false) :=
  by rcases z with ⟨a,b⟩; revert a b s; decide

/-- The input !c selects a nontrivial stripe at every positive letter.
    At an unmarked letter the choice is immaterial. -/
theorem successor {s : Bool} (g : SectionLaw P true s t) {C : α → Prop}
    (closed : ∀ i, C i → ∀ j ∈ P i, C j)
    (eq : ∀ i, C i → mass (cost P) (P i) = 2 * cost P i)
    {i : α} (hi : C i) (hn : label P i ≠ (false,false))
    (x : Bool) (hx : shear P (P i) = false ∨ x = !second P (P i)) :
    (∃ j, C j ∧ label P j = Flat.update true s (label P i)) ∧
    ((label P i).2 = true → (∀ j, C j → label P j ≠ (false,false)) →
      (stripe x (P i)).length = 1) := by
  obtain ⟨hs,hw⟩ := (balance g i).2 (eq i hi)
  have act : Flat.sig P (sweep P x (P i)) = Flat.update true s (label P i) := by
    rw [child_sig g]
    exact (by decide : ∀ a b c t x s : Bool, (b = true → a = t) →
      (b = false ∨ x = !c) → target s a b c t x = Flat.update true s (tag a b c)) _ _ _ _ _ _ hs hx
  have nz : Flat.sig P (sweep P x (P i)) ≠ (false,false) := act ▸ rotate_ne s _ hn
  have hm := hw x
  have active : ∀ z : Bool × Bool, z ≠ (false,false) → charge z = 2 := by
    rintro ⟨a,b⟩; revert a b; decide
  rw [active _ nz] at hm
  have keep (j) (hj : j ∈ stripe x (P i)) := closed i hi j (stripe_subset x hj)
  have hb := g.flat i x
  rw [sweep_stripe] at hb nz act
  obtain ⟨j,hj,hp⟩ := positive (P := P) (w := stripe x (P i)) (by omega)
  obtain ⟨ha,hl⟩ := stripe_label hm
    (fun k hk => ((balance g k).2 (eq _ (keep k hk))).1) hb nz hj hp
  refine ⟨⟨j,keep j hj,ha.trans act⟩,fun h all => hl ?_ ?_⟩
  · exact (congrArg Prod.fst act).trans h
  · exact fun k hk he => all k (keep k hk) ((zero_iff P k).mp he)

/-- The cycle and the parity step are entirely local to an equality set. -/
theorem closed_labels (g : Shape P t) {C : α → Prop}
    (closed : ∀ i, C i → ∀ j ∈ P i, C j)
    (eq : ∀ i, C i → mass (cost P) (P i) = 2 * cost P i)
    (seed₀ : ∃ i, C i ∧ 0 < cost P i) :
    ∀ z : Bool × Bool, ∃ i, C i ∧ label P i = z := by
  let seen (z : Bool × Bool) := ∃ i, C i ∧ label P i = z
  have step {z} (h : seen z) (hn : z ≠ (false,false)) : seen (rotate z) := by
    obtain ⟨i,hi,rfl⟩ := h
    exact (successor g closed eq hi hn _ (Or.inr rfl)).1
  obtain ⟨i,hi,hi'⟩ := seed₀
  have seed : seen (label P i) := ⟨i,hi,rfl⟩
  have hn : label P i ≠ (false,false) := fun h => (Nat.ne_of_gt hi') ((zero_iff P i).mpr h)
  have all (z) (hz : z ≠ (false,false)) : seen z := by
    have cycle : ∀ p z : Bool × Bool, p ≠ (false,false) → z ≠ (false,false) →
        z = p ∨ z = rotate p ∨ z = rotate (rotate p) := by
      rintro ⟨a,b⟩ ⟨c,d⟩; revert a b c d; decide
    rcases cycle _ _ hn hz with rfl | rfl | rfl
    · exact seed
    · exact step seed hn
    · exact step (step seed hn) (rotate_ne true _ hn)
  have zero : seen (false,false) := by
    apply Classical.byContradiction
    intro he
    obtain ⟨j,hj,lab⟩ := all (true,true) (by decide)
    have bits : parity (P j) = true ∧ shear P (P j) = false :=
      (by decide : ∀ a b c, tag a b c = (true,true) → a = true ∧ b = false) _ _ _ lab
    have len (x) : (stripe x (P j)).length = 1 :=
      (successor g closed eq hj (by rw [lab]; decide) x (Or.inl bits.2)).2 (congrArg Prod.snd lab)
        (fun k hk h => he ⟨k,hk,h⟩)
    have count := stripe_mass (Function.const α 1) (P j)
    simp only [mass,List.map_const,List.sum_replicate_nat,Nat.mul_one,len] at count
    have := bits.1
    simp [parity,← count] at this
  exact fun z => if h : z = (false,false) then h.symm ▸ zero else all z h

theorem cost_bound (P : Table α) (i : α) : cost P i ≤ 2 :=
  (by decide : ∀ a b c, fee a b c ≤ 2) _ _ _

/-- All four labels occur among bounded letters on the same plateau. -/
theorem saturated_labels (g : Shape P t) {w : List α} (hb : Bounded P w)
    (hp : 0 < mass (cost P) w) :
    ∀ z : Bool × Bool, ∃ i, Bounded P [i] ∧ label P i = z ∧
      mass (cost P) (P i) = 2 * cost P i := by
  obtain ⟨C,closed,eq,seed,reach⟩ :=
    peak_support hb (cost_bound P) (fun i => (balance g i).1) hp
  intro z
  obtain ⟨i,hi,hz⟩ := closed_labels g closed eq seed z
  obtain ⟨ys,hy⟩ := reach i hi
  exact ⟨i,bounded_letters.mp (bounded_run hb ys) i hy,hz,eq i hi⟩

/-- A bounded positive word forces all four labels on any alphabet. -/
theorem four_labels (g : Shape P t) {w : List α} (hb : Bounded P w)
    (hp : 0 < mass (cost P) w) : ∀ z : Bool × Bool, ∃ i, label P i = z := by
  intro z
  obtain ⟨i,_,hi,_⟩ := saturated_labels g hb hp z
  exact ⟨i,hi⟩

/-- If the mask starts with a1, a token in the first stripe has a nonzero
    first flip. No section law is needed for this implication. -/
theorem positive_of_flip {w : List α} (root : parity (sweep P false w) = true) :
    0 < mass (cost P) w := by
  rw [sweep_stripe] at root
  have := lower P (stripe false w)
  rw [root] at this
  rw [← stripe_mass]
  have h : ∀ b c, 0 < fee true b c := by decide
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (h _ _) this) (Nat.le_add_right _ _)

theorem obstruction (i j k : α) (cover : ∀ l, l = i ∨ l = j ∨ l = k)
    (g : Shape P t) (hf : FullProjection P) : False := by
  obtain ⟨m,⟨w,hw⟩,ha,_⟩ := hf true false
  have root : parity (sweep P false w) = true := (hw.2 [false]).trans ha
  have pos := positive_of_flip root
  have miss : ∀ x y z : Bool × Bool, ∃ a b : Bool, (a,b) ≠ x ∧ (a,b) ≠ y ∧ (a,b) ≠ z := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; revert a b c d e f; decide
  obtain ⟨a,b,ha',hb',hc'⟩ := miss (label P i) (label P j) (label P k)
  obtain ⟨l,hl⟩ := four_labels g hw.1 pos (a,b)
  rw [← hl] at ha' hb' hc'
  rcases cover l with rfl | rfl | rfl <;> contradiction

abbrev A := Fin 3

set_option linter.unusedVariables false in
/-- Keep the ternary interface, including the named parameter hs.
    The obstruction itself needs no mark. -/
theorem exclude {P : Table A} (hf : FullProjection P) (hs : ∃ l, shear P (P l) = true)
    (span : Spanned P) (h : NoChildShear P) (hr : Recurs P true true) : False := by
  obtain ⟨r,s,t,he,law⟩ := shear_coefficients span hf h
  have compare (a b) : (a ^^ b) = ((r && a) ^^ (s && b)) := by
    obtain ⟨m,hm,ha,hb⟩ := hf a b
    simpa [ha,hb] using (hr m hm 0).symm.trans (he m hm 0)
  have A : r = true := by simpa using (compare true false).symm
  have B : s = true := by simpa using (compare false true).symm
  apply obstruction 0 1 2 (by decide) (t := t) _ hf
  exact ⟨fun i x => by simpa [sweep] using h false [i] x, by simpa [A,B] using law⟩

end Primitive

variable {α : Type} {P : Table α}

theorem Flat.no_primitive (i j k : α) (cover : ∀ l, l = i ∨ l = j ∨ l = k)
    (hf : FullProjection P) (hb : ∀ x w, shear P (sweep P x w) = false) :
    ¬Flat.Evolves P true true := by
  intro he
  exact Primitive.obstruction i j k cover (SectionLaw.of_flat hb he) hf

/-- Full projection and zero shear force one of the three maximal spaces. -/
theorem upper_three_flat (i j k : α) (cover : ∀ l, l = i ∨ l = j ∨ l = k)
    (hf : FullProjection P) (hb : ∀ x w, shear P (sweep P x w) = false) :
    (∀ m, spectrum P m → space .V m) ∨
    (∀ m, spectrum P m → space .VI m) ∨
    (∀ m, spectrum P m → space .VII m) := by
  obtain ⟨r,s,he⟩ := Flat.evolution i j k cover hf hb
  cases r <;> cases s
  · left
    intro u hu n
    exact Flat.recurrence he hu n
  · right; left
    intro u hu n
    simpa using Flat.recurrence he hu n
  · right; right
    intro u hu n
    simpa using Flat.recurrence he hu n
  · exact False.elim (Flat.no_primitive i j k cover hf hb he)

end ClockSpectra
