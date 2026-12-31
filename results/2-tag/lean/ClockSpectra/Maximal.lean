import ClockSpectra.Classification
import ClockSpectra.SectionBound

/-!
# Recognizing the three maximal spectra and bounding every price

Three distinct character pairs suffice. Products of two letters cover the
quotient. Taking two such products in either order or taking a square
supplies both lifts, at token length four. When all marks are odd, three
suffice for translations. The argument does not require an eraser.
-/
namespace ClockSpectra.Maximal
open SectionLaw
abbrev Letters := Fin 3
abbrev Pair := Bool × Bool
variable {P : Table Letters} {r s t : Bool} {m n : Nat} {p q : Bits}

def Marked (P : Table Letters) := ∃ i, shear P (P i) = true
def MarksOdd (P : Table Letters) := ∀ i, shear P (P i) = true → parity (P i) = true
def AllBounded (P : Table Letters) := ∀ i, Bounded P [i]

def distinct (f : Letters → Pair) := ∀ i j, f i = f j → i = j

def Separates (P : Table Letters) :=
  ((∀ i, shear P (P i) = false) ∧ distinct fun i => (parity (P i), second P (P i))) ∨
  (Marked P ∧ distinct fun i => (parity (P i), shear P (P i)))

theorem separates (h : FullProjection P) : Separates P := by
  by_cases b : Marked P
  · exact Or.inr ⟨b,fun _ _ e => sig_injective h b (congrArg Prod.fst e) (congrArg Prod.snd e)⟩
  have hz (i) := Bool.eq_false_iff.mpr (fun e => b ⟨i,e⟩)
  exact Or.inl ⟨hz,fun _ _ e => flat_injective h hz (congrArg Prod.fst e) (congrArg Prod.snd e)⟩

/-- Exact powers of a set of signatures. Length counts the indices. -/
def At (P : Table Letters) (n : Nat) (q : Bits) :=
  ∃ w : List Letters, w.length = n ∧ sig P (w.flatMap P) = q

theorem At.one (P : Table Letters) (i : Letters) : At P 1 (sig P (P i)) :=
  ⟨[i],rfl,by simp⟩

theorem At.prod (h : At P n p) (k : At P m q) : At P (n+m) (mul p q) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := k
  exact ⟨u++v,List.length_append,by
    simp only [List.flatMap_append,sig,mul,parity_append,shear_append,Primitive.second_mul]⟩

/-- A set of three points in the binary plane meets every translate of itself. -/
theorem plane {f : Letters → Pair} (sep : distinct f) (a b : Bool) :
    ∃ i j, ((f i).1 ^^ (f j).1) = a ∧ ((f i).2 ^^ (f j).2) = b := by
  have meet : ∀ x y z : Pair, x ≠ y → y ≠ z → z ≠ x → ∀ d e : Bool,
      ∃ p ∈ [x,y,z], ∃ q ∈ [x,y,z], (p.1 ^^ q.1) = d ∧ (p.2 ^^ q.2) = e := by
    rintro ⟨x,u⟩ ⟨y,v⟩ ⟨z,w⟩
    revert x u y v z w
    decide
  have pick {p} (hp : p ∈ [f 0, f 1, f 2]) : ∃ i, f i = p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨p,hp,q,hq,e⟩ := meet (f 0) (f 1) (f 2)
    (fun h => absurd (sep _ _ h) (by decide)) (fun h => absurd (sep _ _ h) (by decide))
    (fun h => absurd (sep _ _ h) (by decide)) a b
  obtain ⟨i,rfl⟩ := pick hp
  obtain ⟨j,rfl⟩ := pick hq
  exact ⟨i,j,e⟩

def AllAt (P : Table Letters) (n : Nat) :=
  ∀ a b c, b = false ∨ Marked P → At P n (a,b,c)

theorem remove_last (a b c u v w : Bool) :
    mul (a ^^ u,b ^^ v,c ^^ w ^^ ((a ^^ u) && v)) (u,v,w) = (a,b,c) := by
  revert a b c u v w
  decide

/-- Appending one fixed generator permutes the available group. -/
theorem AllAt.step (h : AllAt P n) : AllAt P (n+1) := by
  intro a b c ok
  let u := parity (P 0)
  let v := shear P (P 0)
  let w := second P (P 0)
  have hb : (b ^^ v) = false ∨ Marked P := by
    rcases ok with rfl | hb
    · cases e : v
      · exact Or.inl rfl
      · exact Or.inr ⟨0,e⟩
    · exact Or.inr hb
  rw [← remove_last a b c u v w]
  exact (h _ _ _ hb).prod (At.one P 0)

theorem AllAt.later (h : AllAt P n) (hle : n ≤ m) : AllAt P m := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.step

theorem flat_two (hz : ∀ i, shear P (P i) = false)
    (sep : distinct fun i => (parity (P i),second P (P i))) : AllAt P 2 := by
  intro a b c ok
  have e : b = false := ok.resolve_right (by rintro ⟨i,h⟩; rw [hz] at h; contradiction)
  obtain ⟨i,j,x,y⟩ := plane sep a c
  change (parity (P i) ^^ parity (P j)) = a at x
  change (second P (P i) ^^ second P (P j)) = c at y
  simpa [sig,mul,hz,e,x,y] using (At.one P i).prod (At.one P j)

/-- Products in opposite orders give both lifts of every nonzero sum
    of distinct nonzero pairs. On the central fibre use squares. -/
theorem two_lifts {A : Nat → Bits → Prop}
    (prod : ∀ {x y}, A n x → A n y → A (n+n) (mul x y))
    (hits : ∀ a b, ∃ c, A n (a,b,c)) (a b c : Bool) : A (n+n) (a,b,c) := by
  by_cases h : a = false ∧ b = false
  · obtain ⟨rfl,rfl⟩ := h
    obtain ⟨z,hz⟩ := hits c c
    simpa [mul] using prod hz hz
  obtain ⟨d,e,f,k,ha,hb,hn⟩ := (by decide : ∀ a b : Bool,
    ¬(a = false ∧ b = false) → ∃ d e f k : Bool,
    (d ^^ f) = a ∧ (e ^^ k) = b ∧ (d && k) ≠ (f && e)) a b h
  obtain ⟨u,hu⟩ := hits d e
  obtain ⟨v,hv⟩ := hits f k
  have choice : (u ^^ v ^^ (d && k)) = c ∨ (v ^^ u ^^ (f && e)) = c :=
    (by decide : ∀ u v c x y : Bool, x ≠ y →
      (u ^^ v ^^ x) = c ∨ (v ^^ u ^^ y) = c) _ _ _ _ _ hn
  rcases choice with h|h
  · simpa [mul,h,ha,hb] using prod hu hv
  · rw [Bool.xor_comm] at ha hb
    simpa [mul,h,ha,hb] using prod hv hu

theorem four (sep : Separates P) : AllAt P 4 := by
  rcases sep with ⟨hz,hs⟩|⟨_,hs⟩
  · exact (flat_two hz hs).later (by decide)
  have hits (a b) : ∃ c, At P 2 (a,b,c) := by
    obtain ⟨i,j,x,y⟩ := plane hs a b
    change (parity (P i) ^^ parity (P j)) = a at x
    change (shear P (P i) ^^ shear P (P j)) = b at y
    rw [← x, ← y]
    exact ⟨_,(At.one P i).prod (At.one P j)⟩
  exact fun a b c _ => two_lifts (A := At P) At.prod hits a b c

/-- If all marks have the same parity, both unmarked parities occur. -/
theorem unmarked {p : Bool}
    (hs : distinct fun i => (parity (P i),shear P (P i)))
    (same : ∀ i, shear P (P i) = true → parity (P i) = p) (a : Bool) :
    ∃ i, parity (P i) = a ∧ shear P (P i) = false := by
  obtain ⟨i,j,u,v⟩ := plane hs (a ^^ p) true
  change (parity (P i) ^^ parity (P j)) = (a ^^ p) at u
  change (shear P (P i) ^^ shear P (P j)) = true at v
  rcases (by decide : ∀ d e f g a p : Bool, (e = true → d = p) →
    (g = true → f = p) → (d ^^ f) = (a ^^ p) → (e ^^ g) = true →
    (d = a ∧ e = false) ∨ (f = a ∧ g = false)) _ _ _ _ _ _ (same i) (same j) u v with h|h
  · exact ⟨i,h⟩
  · exact ⟨j,h⟩

/-- If all marks are odd, a mark's square flips the second bit.
    The remaining two letters supply unmarked representatives of each parity. -/
theorem three (sep : Separates P) (odd : MarksOdd P) (a c : Bool) :
    At P 3 (a,false,c) := by
  rcases sep with ⟨hz,hs⟩|⟨⟨k,hk⟩,hs⟩
  · exact (flat_two hz hs).step _ _ _ (Or.inl rfl)
  obtain ⟨i,ha,hb⟩ := unmarked hs odd a
  have bit (x) : At P 2 (false,false,x) := by
    cases x
    · simpa [sig,mul,hb] using (At.one P i).prod (At.one P i)
    · simpa [sig,mul,hk,odd k hk] using (At.one P k).prod (At.one P k)
  simpa [sig,mul,ha,hb] using (bit (c ^^ second P (P i))).prod (At.one P i)

/-- A finite representation of the exact powers used below. -/
def powers (P : Table Letters) : Nat → List Bits
  | 0 => [(false,false,false)]
  | n+1 => [0,1,2].flatMap fun i => (powers P n).map (mul (sig P (P i)))

theorem mem_powers : q ∈ powers P n ↔ At P n q := by
  induction n generalizing q with
  | zero =>
    simp only [powers,List.mem_singleton]
    refine ⟨by rintro rfl; exact ⟨[],rfl,rfl⟩,?_⟩
    rintro ⟨w,h,rfl⟩
    rw [List.length_eq_zero_iff.mp h]
    rfl
  | succ n ih =>
    rw [powers,List.mem_flatMap]
    constructor
    · rintro ⟨i,_,h⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      rw [Nat.add_comm]
      exact (At.one P i).prod (ih.mp hp)
    · rintro ⟨_|⟨i,w⟩,h,rfl⟩
      · contradiction
      exact ⟨i,(by decide : ∀ i : Letters, i ∈ [0,1,2]) _,List.mem_map.mpr
        ⟨_,ih.mpr ⟨w,Nat.succ.inj h,rfl⟩,by
          simp only [sig,mul,List.flatMap_cons,parity_append,shear_append,Primitive.second_mul]⟩⟩

/-- Exact token test under the law. The two-bit table alone determines
    the attainable lengths for the indicated suffix. -/
theorem token_iff (law : SectionLaw P r s t) (hb : AllBounded P) (u : Mask) (n : Nat) :
    TokenLength P u n ↔ Follows r s u ∧ At P n (u 0,false,u 1) := by
  constructor
  · intro tok
    obtain ⟨m,hm,rfl⟩ := (suffix_member_iff P u).mpr ⟨n,tok⟩
    obtain ⟨w,hw,_,ht⟩ := tok
    exact ⟨law.recurs m hm,w,hw,Prod.ext (ht []) (Prod.ext (shear_translates ht) (ht [false]))⟩
  · rintro ⟨h,w,hw,e⟩
    simp only [sig,Prod.mk.injEq] at e
    exact ⟨w,hw,bounded_letters.mpr (fun i _ => hb i),law.translation h e.2.1 e.1 e.2.2⟩

theorem length_iff (law : SectionLaw P r s t) (hb : AllBounded P) (a : Bool) (u : Mask)
    (n : Nat) : ProgramLength P (prepend a u) n ↔
      Follows r s u ∧ ∃ j, n = 2*j+a.toNat ∧
        At P j (u 0,false,u 1) ∧ At P (j+a.toNat) (u 0,false,u 1) := by
  simp only [interleaving,token_iff law hb]
  constructor
  · rintro ⟨j,hn,⟨h,h₀⟩,_,h₁⟩
    exact ⟨h,j,hn,h₀,h₁⟩
  · rintro ⟨h,j,hn,h₀,h₁⟩
    exact ⟨j,hn,⟨h,h₀⟩,h,h₁⟩

theorem long (law : SectionLaw P r s t) (hb : AllBounded P) (sep : Separates P)
    {u : Mask} (hu : Follows r s u) (a : Bool) {j : Nat} (hle : 4 ≤ j) :
    ProgramLength P (prepend a u) (2*j+a.toNat) :=
  (length_iff law hb a u _).mpr ⟨hu,j,rfl,(four sep).later hle _ _ _ (Or.inl rfl),
    (four sep).later (Nat.le_trans hle (Nat.le_add_right _ _)) _ _ _ (Or.inl rfl)⟩

/-- No upper bound on the lengths of the productions. -/
theorem spectrum_iff (law : SectionLaw P r s t) (hb : AllBounded P)
    (sep : Separates P) (m : Mask) : spectrum P m ↔ Follows r s (shift m) := by
  refine ⟨law.recurs m, fun h => ?_⟩
  have he : m = prepend (m 0) (shift m) := by funext j; cases j <;> rfl
  rw [he,spectrum_iff_length]
  exact ⟨_,long law hb sep h _ (Nat.le_refl _)⟩

def continuation (r s a b : Bool) : Mask
  | 0 => a
  | 1 => b
  | n+2 => (r && continuation r s a b n) ^^ (s && continuation r s a b (n+1))

/-- All parts of the test are finite. SectionLaw.graph_iff supplies the
    boundedness check, and only six triples of coefficients are needed. -/
theorem full_iff (P : Table Letters) : FullProjection P ↔
    Separates P ∧ AllBounded P ∧ ∃ r s t : Bool, SectionLaw P r s t ∧ (r && s) = false := by
  refine ⟨fun h => ⟨separates h,full_bounded h,h.law⟩,?_⟩
  rintro ⟨sep,hb,r,s,t,law,_⟩ a b
  let u := continuation r s a b
  have hu : Follows r s u := by intro n; exact continuation.eq_3 _ _ _ _ n
  exact ⟨prepend false u,(spectrum_iff law hb sep _).mpr hu,continuation.eq_1 r s a b,
    continuation.eq_2 r s a b⟩

def name (r s : Bool) : Label := if r then .VII else if s then .VI else .V

theorem name_iff (ok : (r && s) = false) (m : Mask) :
    space (name r s) m ↔ Follows r s (shift m) := by
  cases r <;> cases s <;> simp_all [name,space,Follows,shift]

/-- A direct recognition theorem for V, VI and VII, including necessity
    of the specified coefficients. -/
theorem class_iff (P : Table Letters) (ok : (r && s) = false) :
    HasClass P (name r s) ↔
      Separates P ∧ AllBounded P ∧ ∃ t : Bool, SectionLaw P r s t := by
  constructor
  · intro hc
    have witness (a b : Bool) : ∃ m, spectrum P m ∧ m 1 = a ∧ m 2 = b ∧
        m 3 = ((r && a) ^^ (s && b)) := by
      let u := continuation r s a b
      have hu : Follows r s u := by intro n; exact continuation.eq_3 _ _ _ _ n
      have ha : u 0 = a := continuation.eq_1 r s a b
      have hb : u 1 = b := continuation.eq_2 r s a b
      exact ⟨prepend false u,(hc _).mpr ((name_iff ok _).mpr hu),ha,hb,
        by change u 2 = _; rw [hu 0,ha,hb]⟩
    have full : FullProjection P := by
      intro a b
      obtain ⟨m,h,ha,hb,_⟩ := witness a b
      exact ⟨m,h,ha,hb⟩
    obtain ⟨d,e,t,g,_⟩ := full.law
    have eq (a b) : ((r && a) ^^ (s && b)) = ((d && a) ^^ (e && b)) := by
      obtain ⟨m,h,ha,hb,hc⟩ := witness a b
      simpa [ha,hb,hc] using g.recurs m h 0
    have he : r = d := by simpa using eq true false
    have hf : s = e := by simpa using eq false true
    exact ⟨separates full,full_bounded full,t,he.symm ▸ hf.symm ▸ g⟩
  · rintro ⟨sep,hb,t,g⟩ m
    exact (spectrum_iff g hb sep m).trans (name_iff ok m).symm

/-- Every admissible parity length at least eight is available. -/
theorem all_long (hf : FullProjection P) {m : Mask} (hm : spectrum P m)
    {j : Nat} (hle : 4 ≤ j) : ProgramLength P m (2*j+(m 0).toNat) := by
  obtain ⟨r,s,t,law,_⟩ := hf.law
  have hh : Follows r s (shift m) := law.recurs m hm
  have he : prepend (m 0) (shift m) = m := by funext k; cases k <;> rfl
  exact he ▸ long law (full_bounded hf) (separates hf) hh (m 0) hle

theorem nine (hf : FullProjection P) {m : Mask} (hm : spectrum P m) :
    ∃ n, n ≤ 9 ∧ Minimum (ProgramLength P m) n := by
  have h := all_long hf hm (Nat.le_refl 4)
  obtain ⟨n,hn⟩ := minimum_exists ⟨_,h⟩
  exact ⟨n,Nat.le_trans (hn.2 _ h) (by cases m 0 <;> decide),hn⟩

end ClockSpectra.Maximal
