import ClockSpectra.Streams

/-! Integer displacement and section sums for isometries acting by ordinary
translation on the cones of a finite binary partition. -/
namespace ClockSpectra.Same
abbrev Act := Mask → Mask
def prod (f g : Act) : Act := fun p => g (f p)
scoped infixl:70 " ⋆ " => ClockSpectra.Same.prod

theorem assoc (f g h : Act) : f ⋆ g ⋆ h = f ⋆ (g ⋆ h) := rfl

def pick (f g : Act) (x : Bool) := if x then g else f

def Sections (f : Act) (r : Bool) (a b : Act) :=
  ∀ x p, f (prepend x p) = prepend (x ^^ r) (pick a b x p)

def digit (i : Int) : Bool := decide (i % 2 = 1)
def carry (i : Int) (x : Bool) := (i+x.toNat)/2

def T (i : Int) (p : Mask) : Mask
  | 0 => p 0 ^^ digit i
  | j+1 => T (carry i (p 0)) (shift p) j

theorem T_step (i : Int) (x : Bool) (p : Mask) :
    T i (prepend x p) = prepend (x ^^ digit i) (T (carry i x) p) := by
  funext n; cases n <;> rfl

theorem T_sections (i : Int) :
    Sections (T i) (digit i) (T (i/2)) (T ((i+1)/2)) := by
  intro x p; rw [T_step]; cases x <;> simp [carry,pick]

@[simp] theorem T_zero : T 0 = id := by
  funext p i
  induction i generalizing p with
  | zero => simp [T,digit]
  | succ i ih =>
    rw [T,show carry 0 (p 0) = 0 by cases p 0 <;> rfl,ih]; rfl

private theorem digit_add (i j : Int) : digit (i+j) = (digit i ^^ digit j) := by
  unfold digit
  by_cases h : i%2 = 1 <;> by_cases k : j%2 = 1 <;> simp [h,k] <;> omega

private theorem carry_add (i j : Int) (x : Bool) :
    carry (i+j) x = carry i x + carry j (x ^^ digit i) := by
  unfold carry digit
  cases x <;> by_cases h : i%2 = 1 <;> simp [h] <;> omega

@[simp] theorem T_add (i j : Int) : T i ⋆ T j = T (i+j) := by
  funext p n
  change T j (T i p) n = _
  induction n generalizing p i j with
  | zero => simp [T,digit_add]
  | succ n ih =>
    have he : shift (T i p) = T (carry i (p 0)) (shift p) := by funext k; rfl
    rw [T,he,ih,show T i p 0 = (p 0 ^^ digit i) from rfl,T,carry_add]

@[simp] theorem left_id (f : Act) : id ⋆ f = f := rfl
@[simp] theorem right_id (f : Act) : f ⋆ id = f := rfl

theorem prepend_eq {a b : Bool} {p q : Mask} (he : prepend a p = prepend b q) :
    a = b ∧ p = q := ⟨congrFun he 0,funext fun j => congrFun he (j+1)⟩

theorem T_faithful {i : Int} (he : T i = id) : i = 0 := by
  suffices ∀ k : Nat, ∀ j : Int, j.natAbs ≤ k → T j = id → j = 0 by
    exact this i.natAbs i (Nat.le_refl _) he
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro j hj h
    have hh (p : Mask) := T_step j false p
    simp only [h,id_eq,carry,Bool.toNat_false,Int.ofNat_zero,Int.add_zero] at hh
    have hd := (prepend_eq (hh zero)).1
    simp [digit] at hd
    have hx : T (j/2) = id := funext fun p => (prepend_eq (hh p)).2.symm
    have := ih _ (by omega) hx
    omega

theorem Sections.join {f g a b c d : Act} {r s : Bool}
    (hf : Sections f r a b) (hg : Sections g s c d) :
    Sections (f ⋆ g) (r ^^ s) (a ⋆ pick c d r) (b ⋆ pick c d (!r)) := by
  intro x p
  rw [prod,hf,hg]
  cases x <;> cases r <;> simp [pick,prod]

inductive Grade : Act → Int → Prop where
  | unit (i : Int) : Grade (T i) i
  | node {f a b : Act} {r : Bool} {i j : Int} :
      Sections f r a b → Grade a i → Grade b j → Grade f (i+j)


variable {f g a b c d : Act} {r s : Bool} {i j : Int}

theorem Grade.reindex (hf : Grade f i) (he : i = j) : Grade f j := he ▸ hf

theorem Grade.right (hf : Grade f i) (k : Int) : Grade (f ⋆ T k) (i+k) := by
  induction hf generalizing k with
  | unit n => rw [T_add]; exact .unit _
  | @node f a b r i j h _ _ iha ihb =>
    have sec := h.join (T_sections k)
    cases r <;> simp only [pick,Bool.false_eq_true,ite_true,ite_false,Bool.not_true,
      Bool.not_false] at sec
    · have g := Grade.node sec (iha _) (ihb _)
      exact g.reindex (by omega)
    · have g := Grade.node sec (iha _) (ihb _)
      exact g.reindex (by omega)

theorem Grade.left (hg : Grade g j) (k : Int) : Grade (T k ⋆ g) (k+j) := by
  induction hg generalizing k with
  | unit n => rw [T_add]; exact .unit _
  | @node g a b r i j h _ _ iha ihb =>
    have sec := (T_sections k).join h
    cases hd : digit k <;> rw [hd] at sec <;> simp only [pick,Bool.false_eq_true,ite_true,
      ite_false,Bool.not_true,Bool.not_false] at sec
    · have g := Grade.node sec (iha _) (ihb _)
      exact g.reindex (by omega)
    · have g := Grade.node sec (ihb _) (iha _)
      exact g.reindex (by omega)

theorem Grade.comp (hf : Grade f i) (hg : Grade g j) : Grade (f ⋆ g) (i+j) := by
  induction hf generalizing g j with
  | unit n => exact hg.left n
  | @node f a b r i j h ha hb iha ihb =>
    cases hg with
    | unit n => exact (Grade.node h ha hb).right _
    | @node g c d s k l h' hc hd =>
      have sec := h.join h'
      cases r <;> simp only [pick,Bool.false_eq_true,ite_true,ite_false,Bool.not_true,
        Bool.not_false] at sec
      · have g := Grade.node sec (iha hc) (ihb hd)
        exact g.reindex (by omega)
      · have g := Grade.node sec (iha hd) (ihb hc)
        exact g.reindex (by omega)

def XorMode (f : Act) (m : Mask) := ∀ p, f p = add p m

theorem Sections.xorMode {m : Mask} (h : Sections f r a b) (ht : XorMode f m) :
    r = m 0 ∧ XorMode a (shift m) ∧ XorMode b (shift m) := by
  have eq (x p) := (h x p).symm.trans (ht (prepend x p))
  exact ⟨by simpa [add,prepend] using congrFun (eq false zero) 0,
    fun p => funext fun j => congrFun (eq false p) (j+1),
    fun p => funext fun j => congrFun (eq true p) (j+1)⟩

theorem Grade.translation {m : Mask} (hf : Grade f i) (ht : XorMode f m) :
    i = 0 ∧ ∃ j : Nat, m j = false := by
  induction hf generalizing m with
  | unit n =>
    have eq : T n ⋆ T n = id := by
      funext p j
      rw [prod,ht,ht]; simp [add]
    rw [T_add] at eq
    have hn := T_faithful eq
    have h0 : n = 0 := by omega
    refine ⟨h0,0,?_⟩
    have h := congrFun (ht zero) 0
    simpa [h0,zero,add] using h.symm
  | node h _ _ iha ihb =>
    obtain ⟨_,ha,hb⟩ := h.xorMode ht
    obtain ⟨h₁,k,hk⟩ := iha ha
    have h₂ := (ihb hb).1
    exact ⟨by omega,k+1,hk⟩

end ClockSpectra.Same
