import MSSC.PackStep

/-! Unequal-width exchange for polynomial multiplication, including one
zero output slot per full product. A closed-form decoder avoids a loop
over successively recovered coordinates. -/
namespace MSSC.Pack.Exchange
variable {a b c d t : Nat}

abbrev U (b c t : Nat) := Fin c × Fin (b+t)
abbrev V (a b c t : Nat) := Fin c × Fin (a+(b+t))
abbrev P (a b c d : Nat) := (Fin (c+1) × Fin b) ⊕ Fin (a+d)
abbrev Q (a b c d : Nat) := (Fin (c+1) × Fin (a+b)) ⊕ Fin d

def source (a b c t : Nat) (x : Fin a) (y : U b c t) (z : V a b c t) : Int :=
  if y.1 = z.1 then mulForm a (b+t) x y.2 z.2 else 0

def target (a b c d : Nat) (x : Fin a) : P a b c d → Q a b c d → Int
  | .inl y, .inl z => if y.1 = z.1 then mulForm a b x y.2 z.2 else 0
  | .inr y, .inr z => mulForm a d x z y
  | _, _ => 0

/-- The full-product test at (i,u) reads a signed interval of blocks.
For u+i*t below c*t take blocks j ≥ i, otherwise negate blocks j < i. -/
def full (c t i u j v : Nat) : Int :=
  if j*t+v = i*t+u then
    (if i ≤ j then 1 else 0) - (if c*t ≤ i*t+u then 1 else 0)
  else 0

def mid (a b d t l j v : Nat) : Int :=
  if j*t+v+l+1 = a+b+d then 1 else 0

theorem full_diff (i m u k : Nat) (hi : i ≤ c) (hm : m ≤ c) (hk : k < c*t) :
    (if m < c then full c t i u m k else 0) -
    (if 0 < m then full c t i u (m-1) (k+t) else 0) =
      if m = i then (if k = u then 1 else 0) else 0 := by
  by_cases h : 0 < m
  · have e : (m-1)*t+(k+t) = m*t+k := by
      rw [Nat.sub_mul,Nat.one_mul]
      have le := Nat.le_mul_of_pos_left t h
      omega
    simp only [full,e,ite_eq_left h]
    by_cases l : m = c
    · subst m
      by_cases hci : c = i
      · subst i; simp [show ¬ c ≤ c-1 by omega]; grind
      · grind
    · have lt : m < c := by omega
      simp only [ite_eq_left lt]
      grind
  · have pos : 0 < c := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)
    rw [show m = 0 by omega]
    simp only [full,ite_eq_left pos,Nat.zero_mul,Nat.zero_add]
    grind

theorem mid_diff (m k l : Nat) (hm : m ≤ c)
    (hk : k < a+b) (hl : l < d) (fit : a+b+d ≤ c*t) :
    (if m < c then mid a b d t l m k else 0) -
    (if 0 < m then mid a b d t l (m-1) (k+t) else 0) = 0 := by
  by_cases h : 0 < m
  · have e : (m-1)*t+(k+t) = m*t+k := by
      rw [Nat.sub_mul,Nat.one_mul]
      have le := Nat.le_mul_of_pos_left t h
      omega
    simp only [mid,e,ite_eq_left h]
    split
    · omega
    · have : m = c := by omega
      subst m
      split <;> omega
  · rw [show m = 0 by omega]
    simp [mid,show k+l+1 ≠ a+b+d by omega]

def block (fit : a+b+d ≤ c*t) (pt : 0 < t) (y : Fin (a+d)) : U b c t :=
  (⟨(a+d-1-y.val)/t,(Nat.div_lt_iff_lt_mul pt).mpr (by omega)⟩,
   ⟨b+(a+d-1-y.val)%t,Nat.add_lt_add_left (Nat.mod_lt _ pt) b⟩)

theorem mid_block (fit : a+b+d ≤ c*t) (pt : 0 < t)
    (x : Fin a) (y : Fin (a+d)) (l : Fin d) :
    mid a b d t l.val (block fit pt y).1.val (x.val+(block fit pt y).2.val) =
      mulForm a d x l y := by
  have h := Nat.div_add_mod (a+d-1-y.val) t
  rw [Nat.mul_comm] at h
  simp only [mid,block,mulForm]
  grind

end MSSC.Pack.Exchange
