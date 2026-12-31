import ClockSpectra.BoundedPowers
import ClockSpectra.TokenCover

/-!
# Exact largest minimum in the eight-mask classes

For a fixed ternary table with full projection, the parities of the marked
productions determine the largest of the eight prices. If there are marks
of both parities, or none at all, it is five. If marks occur and have a
single parity, the price is seven for odd and nine for even.
-/
namespace ClockSpectra.Maximal
open SectionLaw
variable {P : Table Letters} {p : Bits} {n : Nat}

def HasMark (P : Table Letters) (a : Bool) :=
  ∃ i, parity (P i) = a ∧ shear P (P i) = true

private theorem price (hf : FullProjection P) (d : Nat)
    (cover : ∀ a c, At P (d+1) (a,false,c))
    (hole : ∃ a c, ¬ At P d (a,false,c)) : Worst P (2*(d+1)+1) := by
  obtain ⟨r,s,t,g,_⟩ := hf.law
  have hb := full_bounded hf
  obtain ⟨v,one⟩ := g.translating_token ⟨0,by simpa [run,sweep] using bounded_run (hb 0) [false]⟩
  have all : TokenCover P (d+1) := by
    rintro u ⟨n,hu⟩
    exact (token_iff g hb ..).mpr ⟨((token_iff g hb ..).mp hu).1,cover _ _⟩
  apply first_cover one all
  rintro j e prev
  obtain rfl : j = d := Nat.succ.inj e
  obtain ⟨a,c,miss⟩ := hole
  let u := continuation r s a c
  have h : TokenLength P u (j+1) :=
    (token_iff g hb ..).mpr ⟨fun i => continuation.eq_3 _ _ _ _ i,cover _ _⟩
  exact miss ((token_iff g hb ..).mp (prev u ⟨_,h⟩)).2

private abbrev gen (P : Table Letters) (i) := sig P (P i)

private theorem factors (h : At P (n+1) p) : ∃ i q, At P n q ∧ mul (gen P i) q = p := by
  obtain ⟨_|⟨i,w⟩,hw,rfl⟩ := h
  · contradiction
  exact ⟨i,_,⟨w,Nat.succ.inj hw,rfl⟩,by
    simp [gen,sig,mul,parity_append,shear_append,Primitive.second_mul]⟩

private theorem single (h : At P 1 p) : ∃ i, gen P i = p := by
  obtain ⟨i,_,⟨w,hw,rfl⟩,e⟩ := factors h
  rw [List.length_eq_zero_iff.mp hw] at e
  exact ⟨i,by simpa [sig,mul,shear,second,sweep,parity,gen] using e⟩

private theorem misses_one (P : Table Letters) : ∃ a c, ¬ At P 1 (a,false,c) := by
  let L := [gen P 0,gen P 1,gen P 2]
  let U : List Bits := [(false,false,false),(false,false,true),(true,false,false),(true,false,true)]
  apply Classical.byContradiction
  intro bad
  have all (a c) : (a,false,c) ∈ L := by
    have h : At P 1 (a,false,c) := Classical.byContradiction fun e => bad ⟨a,c,e⟩
    obtain ⟨i,e⟩ := single h
    rw [← e]
    exact List.mem_map.mpr ⟨i,(by decide : ∀ i : Letters, i ∈ [0,1,2]) i,rfl⟩
  have sub : U ⊆ L := by
    intro t ht
    simp only [U,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> exact all _ _
  have hn : U.Nodup := by decide
  exact (by decide : ¬ 4 ≤ 3) (hn.length_le_of_subset sub)

theorem worst_flat (hf : FullProjection P) (flat : ∀ i, shear P (P i) = false) :
    Worst P 5 :=
  price hf 1 (fun a c => flat_two flat (fun _ _ e =>
    flat_injective hf flat (congrArg Prod.fst e) (congrArg Prod.snd e)) a _ c (Or.inl rfl)) (misses_one P)

private theorem injective (hf : FullProjection P) (m : Marked P) :
    distinct (fun i => (parity (P i),shear P (P i))) :=
  fun _ _ h => sig_injective hf m (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem worst_mixed (hf : FullProjection P) (he : HasMark P false) (ho : HasMark P true) :
    Worst P 5 := by
  obtain ⟨i,ai,bi⟩ := he
  obtain ⟨j,aj,bj⟩ := ho
  apply price hf 1 _ (misses_one P)
  intro a c
  cases a
  · cases c
    · simpa [mul,sig,ai,bi] using (At.one P i).prod (At.one P i)
    · simpa [mul,sig,aj,bj] using (At.one P j).prod (At.one P j)
  · have either : (second P (P i) ^^ second P (P j)) = c ∨
        (second P (P j) ^^ second P (P i) ^^ true) = c :=
      (by decide : ∀ u v c : Bool, (u ^^ v) = c ∨ (v ^^ u ^^ true) = c) _ _ _
    rcases either with e|e
    · simpa [mul,sig,ai,bi,aj,bj,e] using (At.one P i).prod (At.one P j)
    · rw [← e]
      simpa [mul,sig,ai,bi,aj,bj] using (At.one P j).prod (At.one P i)

/-- With odd marks, only the two unmarked tokens can supply a product
    of odd row parity and zero shear at length two. Their order is immaterial. -/
theorem worst_odd (hf : FullProjection P) (hm : Marked P) (odd : MarksOdd P) :
    Worst P 7 := by
  have sep := separates hf
  have hs := injective hf hm
  obtain ⟨e,ae,be⟩ := unmarked hs odd false
  obtain ⟨u,au,bu⟩ := unmarked hs odd true
  let c := second P (P e) ^^ second P (P u)
  have hole : ¬ At P 2 (true,false,!c) := by
    intro h
    obtain ⟨i,q,hq,eq⟩ := factors h
    obtain ⟨j,rfl⟩ := single hq
    simp only [gen,sig,mul,Prod.mk.injEq] at eq
    have order : (i = e ∧ j = u) ∨ (i = u ∧ j = e) := by
      rcases (by decide : ∀ a b c d : Bool, (b = true → a = true) → (d = true → c = true) →
        (a ^^ c) = true → (b ^^ d) = false →
        (a = false ∧ b = false ∧ c = true ∧ d = false) ∨
        (c = false ∧ d = false ∧ a = true ∧ b = false)) _ _ _ _
          (odd i) (odd j) eq.1 eq.2.1 with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
      · exact Or.inl ⟨hs _ _ (by simp [a,b,ae,be]),hs _ _ (by simp [c,d,au,bu])⟩
      · exact Or.inr ⟨hs _ _ (by simp [c,d,au,bu]),hs _ _ (by simp [a,b,ae,be])⟩
    have f := eq.2.2
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [c,be,bu,Bool.xor_comm] at f
  exact price hf 2 (three sep odd) ⟨true,!c,hole⟩

def MarksEven (P : Table Letters) := ∀ i, shear P (P i) = true → parity (P i) = false

set_option synthInstance.maxSize 4096 in
/-- With even marks the three projections are 00, 01 and 10. A central
    product of three factors uses the central generator and an equal pair. -/
private theorem three_center (hs : distinct fun i => (parity (P i),shear P (P i)))
    (even : MarksEven P) {e} (ae : parity (P e) = false) (be : shear P (P e) = false)
    {z} (h : At P 3 (false,false,z)) : z = second P (P e) := by
  obtain ⟨i,q,hq,eq⟩ := factors h
  obtain ⟨j,p,hp,rfl⟩ := factors hq
  obtain ⟨k,rfl⟩ := single hp
  simp only [gen,sig,mul,Prod.mk.injEq] at eq
  have shape : (i=e ∧ j=k) ∨ (j=e ∧ i=k) ∨ (k=e ∧ i=j) := by
    rcases (by decide : ∀ a b c d f g : Bool,
      (b = true → a = false) → (d = true → c = false) → (g = true → f = false) →
      (a ^^ (c ^^ f)) = false → (b ^^ (d ^^ g)) = false →
      (a = false ∧ b = false ∧ c = f ∧ d = g) ∨
      (c = false ∧ d = false ∧ a = f ∧ b = g) ∨
      (f = false ∧ g = false ∧ a = c ∧ b = d)) _ _ _ _ _ _
        (even i) (even j) (even k) eq.1 eq.2.1 with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩
    · exact .inl ⟨hs _ _ (by simp [a,b,ae,be]),hs _ _ (by simp [c,d])⟩
    · exact .inr (.inl ⟨hs _ _ (by simp [a,b,ae,be]),hs _ _ (by simp [c,d])⟩)
    · exact .inr (.inr ⟨hs _ _ (by simp [a,b,ae,be]),hs _ _ (by simp [c,d])⟩)
  have square (t) : (parity (P t) && shear P (P t)) = false := by
    cases b : shear P (P t)
    · exact Bool.and_false _
    · simp [even t b]
  rw [← eq.2.2]
  rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [ae,be,square,Bool.xor_comm]

theorem worst_even (hf : FullProjection P) (hm : Marked P) (even : MarksEven P) :
    Worst P 9 := by
  have all := four (separates hf)
  have hs := injective hf hm
  obtain ⟨e,ae,be⟩ := unmarked hs even false
  let c := second P (P e)
  have miss3 : ¬ At P 3 (false,false,!c) := by
    intro h
    have t := three_center hs even ae be h
    simp [c] at t
  exact price hf 3 (fun a c => all a _ c (Or.inl rfl)) ⟨false,!c,miss3⟩

private def markedAt (P : Table Letters) (a : Bool) :=
  [0,1,2].any fun i => (parity (P i) == a) && shear P (P i)

private theorem markedAt_iff (P : Table Letters) (a) : markedAt P a = true ↔ HasMark P a := by
  simp only [markedAt,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,HasMark,
    (by decide : ∀ i : Letters, i ∈ [0,1,2]),true_and]

/-- A single scan for each mark parity computes the maximum of all eight prices. -/
def largest (P : Table Letters) :=
  match markedAt P false, markedAt P true with
  | true, false => 9
  | false, true => 7
  | _, _ => 5

theorem exact_price (hf : FullProjection P) : Worst P (largest P) := by
  unfold largest
  cases e : markedAt P false <;> cases o : markedAt P true
  · apply worst_flat hf
    intro i
    apply Bool.eq_false_iff.mpr
    intro h
    cases a : parity (P i)
    · exact Bool.false_ne_true (e.symm.trans ((markedAt_iff ..).mpr ⟨i,a,h⟩))
    · exact Bool.false_ne_true (o.symm.trans ((markedAt_iff ..).mpr ⟨i,a,h⟩))
  · obtain ⟨i,_,hi⟩ := (markedAt_iff ..).mp o
    apply worst_odd hf ⟨i,hi⟩
    intro j hj
    cases a : parity (P j)
    · exact False.elim (Bool.false_ne_true (e.symm.trans ((markedAt_iff ..).mpr ⟨j,a,hj⟩)))
    · rfl
  · obtain ⟨i,_,hi⟩ := (markedAt_iff ..).mp e
    apply worst_even hf ⟨i,hi⟩
    intro j hj
    cases a : parity (P j)
    · rfl
    · exact False.elim (Bool.false_ne_true (o.symm.trans ((markedAt_iff ..).mpr ⟨j,a,hj⟩)))
  · exact worst_mixed hf ((markedAt_iff ..).mp e) ((markedAt_iff ..).mp o)

end ClockSpectra.Maximal
