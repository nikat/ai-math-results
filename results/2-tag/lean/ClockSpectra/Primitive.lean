import ClockSpectra.Signature
import ClockSpectra.Rigidity

/-! A weight argument excluding the primitive quadratic in the nonzero shear case.
Only the root, shear and second flip are needed. -/
namespace ClockSpectra.Primitive
abbrev A := Fin 3
variable {P : Table A}

def fee (a b c : Bool) : Nat := if b then 1 else a.toNat + c.toNat
def cost (P : Table A) (i : A) := fee (parity (P i)) (shear P (P i)) (second P (P i))

theorem second_mul (P : Table A) (u v : List A) :
    second P (u ++ v) =
      (second P u ^^ second P v ^^ (parity u && shear P v)) := by
  unfold second shear
  rw [sweep_append, parity_append, Bool.false_xor]
  cases parity u
  · simp
  · exact (by decide : ∀ a b c : Bool, (a ^^ c) = (a ^^ b ^^ (true && (b ^^ c)))) _ _ _

def Occurs (P : Table A) (a b c : Bool) (n : Nat) :=
  ∃ i, parity (P i) = a ∧ shear P (P i) = b ∧ second P (P i) = c ∧ cost P i = n

theorem trivial_cost {i : A} (h : cost P i = 0) :
    parity (P i) = false ∧ shear P (P i) = false ∧ second P (P i) = false :=
  (by decide : ∀ a b c, fee a b c = 0 → a = false ∧ b = false ∧ c = false) _ _ _ h

theorem cheap (P : Table A) (u : List A) (h : mass (cost P) u ≤ 1) :
    (mass (cost P) u = 0 ∧ parity (u.flatMap P) = false ∧
      shear P (u.flatMap P) = false ∧ second P (u.flatMap P) = false) ∨
    (mass (cost P) u = 1 ∧
      Occurs P (parity (u.flatMap P)) (shear P (u.flatMap P)) (second P (u.flatMap P)) 1) := by
  induction u with
  | nil => exact Or.inl ⟨rfl,rfl,rfl,rfl⟩
  | cons i u ih =>
    rw [mass_cons] at h
    rw [mass_cons,List.flatMap_cons,parity_append,shear_append,second_mul]
    specialize ih (by omega)
    by_cases z : cost P i = 0
    · obtain ⟨a,b,c⟩ := trivial_cost z
      simpa only [a,b,c,z,Bool.false_and,Bool.false_xor,Bool.xor_false,Nat.zero_add] using ih
    rcases ih with ⟨n,a,b,c⟩ | ⟨n,_⟩
    · right
      refine ⟨by omega, i, ?_,?_,?_,by omega⟩ <;> simp [a,b,c]
    · omega

def child (P : Table A) (i : A) (x : Bool) := sweep P x (P i)
def weight (P : Table A) (i : A) (x : Bool) := mass (cost P) (stripe x (P i))

theorem sum (P : Table A) (i : A) :
    mass (cost P) (P i) = weight P i false + weight P i true := by
  unfold weight
  generalize P i = w
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [stripe,Bool.false_eq_true,ite_true,ite_false,mass_cons]
    omega

structure Shape (P : Table A) (t : Bool) : Prop where
  inj : ∀ {i j}, parity (P i) = parity (P j) → shear P (P i) = shear P (P j) → i = j
  flat : ∀ i x, shear P (child P i x) = false
  first : ∀ i x, parity (child P i x) = (second P (P i) ^^ (x && shear P (P i)))
  next : ∀ i x, second P (child P i x) =
    (parity (child P i x) ^^ parity (P i) ^^ (t && shear P (P i)))

variable {t : Bool}

theorem lower (g : Shape P t) (i : A) (x : Bool) :
    fee (parity (child P i x)) false (second P (child P i x)) ≤ weight P i x ∧
    ((parity (P i) && !shear P (P i) && second P (P i)) = true → 2 ≤ weight P i x) := by
  have hf := g.flat i x
  have hp := g.first i x
  by_cases small : weight P i x ≤ 1
  · have h := cheap P (stripe x (P i)) small
    rw [← sweep_stripe] at h
    unfold child at hf hp ⊢
    rw [hf] at h
    rcases h with ⟨hm,ha,hc⟩ | ⟨hm,l,ha,hb,hc,hl⟩
    · constructor
      · simp [ha,hc,fee]
      · intro h₀
        simp at h₀
        obtain ⟨⟨hi,hb'⟩,hc'⟩ := h₀
        simp [ha,hb',hc'] at hp
    · change weight P i x = 1 at hm
      constructor
      · rw [hm, ← ha, ← hc, ← hb]
        exact Nat.le_of_eq hl
      · intro h₀
        simp at h₀
        obtain ⟨⟨hi,hb'⟩,hc'⟩ := h₀
        have hl' : l = i := g.inj (ha.trans (hp.trans (by simp [hb',hc',hi]))) (hb.trans hb'.symm)
        subst l
        simp [cost,hi,hb',hc',fee] at hl
  · have lim : ∀ a c, fee a false c ≤ 2 := by decide
    exact ⟨Nat.le_trans (lim _ _) (by omega), fun _ => by omega⟩


def Due (a b c t x : Bool) : Nat :=
  let y := c ^^ (x && b)
  if a && !b && c then 2 else fee y false (y ^^ a ^^ (t && b))

theorem due_le (g : Shape P t) (i : A) (x : Bool) :
    Due (parity (P i)) (shear P (P i)) (second P (P i)) t x ≤ weight P i x := by
  have h := lower g i x
  unfold Due
  dsimp only
  split
  · exact h.2 ‹_›
  · simpa only [g.next,g.first] using h.1

theorem monotone (g : Shape P t) (i : A) :
    2 * cost P i ≤ mass (cost P) (P i) := by
  have step : ∀ a b c s, 2 * fee a b c ≤ Due a b c s false + Due a b c s true := by decide
  rw [sum]
  exact Nat.le_trans (step _ _ _ t) (Nat.add_le_add (due_le g i false) (due_le g i true))

def Equal (P : Table A) := ∀ i, mass (cost P) (P i) = 2 * cost P i

theorem no01 (g : Shape P t) (e : Equal P) (i : A)
    (ha : parity (P i) = false) (hb : shear P (P i) = false) :
    second P (P i) = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  have h := e i
  have l := due_le g i false
  have r := due_le g i true
  rw [sum] at h
  simp [cost,Due,fee,ha,hb,hc] at h l r
  omega

theorem min_two (g : Shape P t) (e : Equal P) (i : A) (x : Bool)
    (ha : parity (child P i x) = false) (hc : second P (child P i x) = true) :
    2 ≤ weight P i x := by
  have hf := g.flat i x
  by_cases small : weight P i x ≤ 1
  · have h := cheap P (stripe x (P i)) small
    rw [← sweep_stripe] at h
    unfold child at ha hf hc
    rw [ha,hf,hc] at h
    rcases h with ⟨_,_,_,h⟩ | ⟨_,j,aj,bj,cj,_⟩
    · contradiction
    · rw [no01 g e j aj bj] at cj
      contradiction
  · omega

theorem no10 (g : Shape P t) (e : Equal P) (i : A)
    (ha : parity (P i) = true) (hb : shear P (P i) = false) :
    second P (P i) = true := by
  cases hc : second P (P i)
  · have bound (x) : 2 ≤ weight P i x :=
      min_two g e i x (by simp [g.first,hc,hb]) (by simp [g.next,g.first,ha,hb,hc])
    have h := e i
    rw [sum] at h
    simp [cost,fee,ha,hb,hc] at h
    have := bound false
    have := bound true
    omega
  · rfl

theorem marked (g : Shape P t) (e : Equal P) (i : A)
    (hb : shear P (P i) = true) : parity (P i) = t := by
  have h := e i
  rw [sum] at h
  simp [cost,fee,hb] at h
  have bound (x) (hx : parity (child P i x) = false) (ne : parity (P i) ≠ t) :
      2 ≤ weight P i x := by
    apply min_two g e i x hx
    rw [g.next,hx,hb]
    exact (by decide : ∀ a b : Bool, a ≠ b → (false ^^ a ^^ (b && true)) = true) _ _ ne
  have other (x) (hx : parity (child P i x) = true) : 1 ≤ weight P i x := by
    have lo := (lower g i x).1
    simp [fee,hx] at lo
    omega
  apply Classical.byContradiction
  intro ne
  cases hc : second P (P i)
  · have := bound false (by simp [g.first,hc]) ne
    have := other true (by simp [g.first,hc,hb])
    omega
  · have := bound true (by simp [g.first,hc,hb]) ne
    have := other false (by simp [g.first,hc])
    omega


theorem low_product (g : Shape P t) (e : Equal P) (u : List A)
    (h : mass (cost P) u ≤ 2) (hb : shear P (u.flatMap P) = false)
    (ha : parity (u.flatMap P) = true) : second P (u.flatMap P) = true := by
  induction u with
  | nil => contradiction
  | cons i u ih =>
    rw [mass_cons] at h
    rw [List.flatMap_cons,shear_append] at hb
    rw [List.flatMap_cons,parity_append] at ha
    rw [List.flatMap_cons,second_mul]
    cases b : shear P (P i)
    · simp [b] at hb
      cases a : parity (P i)
      · simp [a] at ha
        simp [no01 g e i a b,ih (by omega) hb ha]
      · have c := no10 g e i a b
        have hc : cost P i = 2 := by simp [cost,fee,a,b,c]
        rcases cheap P u (by omega) with ⟨_,_,_,hu⟩ | ⟨hu,_⟩
        · simp [hb,c,hu]
        · omega
    · have hu : shear P (u.flatMap P) = true := by simpa [b] using hb
      have hc : cost P i = 1 := by simp [cost,fee,b]
      rcases cheap P u (by omega) with ⟨_,_,hz,_⟩ | ⟨_,j,aj,bj,_⟩
      · rw [hu] at hz; contradiction
      · rw [← aj,marked g e i b,marked g e j (bj.trans hu),Bool.xor_self] at ha
        contradiction

theorem impossible (g : Shape P t) (e : Equal P)
    (hf : FullProjection P) : False := by
  have every (i) : parity (P i) = (t && shear P (P i)) := by
    cases b : shear P (P i)
    · cases a : parity (P i)
      · simp
      have c := no10 g e i a b
      have h := e i
      rw [sum] at h
      have r := (lower g i true).2 (by simp [a,b,c])
      simp [cost,fee,a,b,c] at h
      have h₁ := low_product g e (stripe false (P i))
        (by change weight P i false ≤ 2; omega)
        (by rw [← sweep_stripe]; exact g.flat i false)
        (by rw [← sweep_stripe]; exact c)
      rw [← sweep_stripe] at h₁
      change second P (child P i false) = true at h₁
      simp [g.next,g.first,a,b,c] at h₁
    · simp [marked g e i b]
  obtain ⟨m,⟨w,hw⟩,h₁,_⟩ := hf true false
  have he := (parity_character P).ext_sweep ((shear_character P).scale t) every false w
  have hp : parity (sweep P false w) = true := (hw.2 [false]).trans h₁
  simp [hp,shear_translates (realizes_step hw false).2] at he

theorem exclude (hf : FullProjection P) (hs : ∃ l, shear P (P l) = true)
    (span : Spanned P) (h : NoChildShear P) (hr : Recurs P true true) : False := by
  obtain ⟨s,hS⟩ := span.multiple hf (third_char h) (by
    intro w m hw
    have he (x) : second P (sweep P x w) = m 2 := hw [x,false]
    simp [transfer,he])
  obtain ⟨r,t,hT⟩ := span _ (adjusted_char h s hS)
  have rel (a b : Bool) : ((a ^^ b) ^^ (s && b)) = (r && a) := by
    obtain ⟨m,hm,ha,hb⟩ := hf a b
    have h₃ : m 3 = (a ^^ b) := by simpa [ha,hb] using hr m hm 0
    obtain ⟨w,hw⟩ := hm
    have h₁ : parity (sweep P false w) = a := (hw.2 [false]).trans ha
    have h₂ : second P (sweep P false w) = b := (hw.2 [false,false]).trans hb
    have h₃' : second P (sweep P false (sweep P false w)) = (a ^^ b) :=
      (hw.2 [false,false,false]).trans h₃
    simpa only [adjusted,h₁,h₂,h₃',shear_translates (realizes_step hw false).2,
      Bool.and_false,Bool.xor_false] using hT false w
  have hs₁ : s = true := by simpa using rel false true
  have hr₁ : r = true := by simpa using (rel true false).symm
  subst s; subst r
  have g : Shape P t := by
    refine ⟨fun a b => sig_injective hf hs a b, ?_, ?_, ?_⟩
    · intro i x
      simpa [sweep,child] using h false [i] x
    · intro i x
      cases x <;> simp [child,second,shear]
    · intro i x
      have u : (second P (sweep P false (P i)) ^^ second P (sweep P true (P i))) =
          shear P (P i) := by simpa [transfer,sweep] using hS false [i]
      have v : (second P (sweep P false (P i)) ^^ parity (sweep P false (P i))) =
          (parity (P i) ^^ (t && shear P (P i))) := by
        simpa [adjusted,sweep,second] using hT false [i]
      unfold child
      generalize parity (P i) = a at *
      generalize eqb : shear P (P i) = b at u v ⊢
      have hb : (parity (sweep P false (P i)) ^^ parity (sweep P true (P i))) = b := by
        exact eqb
      cases x
      · exact (by decide : ∀ z f a t b : Bool, (z ^^ f) = (a ^^ (t && b)) →
          z = (f ^^ a ^^ (t && b))) _ _ _ _ _ v
      · exact (by decide : ∀ z y f j a t b : Bool, (z ^^ y) = b →
          (z ^^ f) = (a ^^ (t && b)) → (f ^^ j) = b →
          y = (j ^^ a ^^ (t && b))) _ _ _ _ _ _ _ u v hb
  obtain ⟨w,hw,hreach⟩ := all_bounded_of_primitive hf hr
  exact impossible g (mass_rigidity hw hreach (cost P) (Or.inl (monotone g))) hf

end ClockSpectra.Primitive
