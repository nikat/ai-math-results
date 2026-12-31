import MSSC.AddressAlgebra

/-! Pick binary columns successively by averaging over the translate
of the previous image. Scores are arbitrary integers and may also
depend on the input address. The zero address is charged exactly. -/
namespace MSSC.Mask.Columns

variable {t w : Nat}

def minimize : (d : Nat) → (Addr d → Int) → Addr d
  | 0, _ => .nil
  | d+1, f =>
    let l := Addr.cons false (minimize d fun x => f (.cons false x))
    let r := Addr.cons true (minimize d fun x => f (.cons true x))
    if f l ≤ f r then l else r

theorem min_le (f : Addr w → Int) (a : Addr w) : f (minimize w f) ≤ f a := by
  induction a with
  | nil => exact Int.le_refl _
  | @cons w b u ih =>
    have l := ih (fun x => f (.cons false x))
    have r := ih (fun x => f (.cons true x))
    rw [minimize]
    dsimp only
    split <;> cases b <;> omega

theorem sum_const (d : Nat) (v : Int) : addressSum d (fun _ => v) = 2^d*v := by
  induction d with
  | zero => simp [addressSum]
  | succ d ih =>
    rw [addressSum,ih,Int.pow_succ,Int.mul_assoc,Int.two_mul,Int.mul_add]

private theorem sum_mono (f g : Addr w → Int) (le : ∀ x, f x ≤ g x) :
    addressSum w f ≤ addressSum w g := by
  induction w with
  | zero => exact le .nil
  | succ w ih =>
    rw [addressSum,addressSum]
    exact Int.add_le_add (ih _ _ fun x => le (.cons false x))
      (ih _ _ fun x => le (.cons true x))

theorem min_average (f : Addr w → Int) :
    2^w*f (minimize w f) ≤ addressSum w f := by
  rw [← sum_const]
  exact sum_mono _ _ (min_le f)

def score (g : Addr t → Addr w) (f : Addr t → Addr w → Int) (z : Addr w) : Int :=
  addressSum t fun a => f a (translate (g a) z)

theorem average (g : Addr t → Addr w) (f : Addr t → Addr w → Int) :
    2^w*score g f (minimize w (score g f)) ≤ addressSum t (fun a => addressSum w (f a)) := by
  apply Int.le_trans (min_average _)
  unfold score
  rw [Suffix.sum_swap w t (fun z a => f a (translate (g a) z))]
  simp only [addressSum_translate]
  exact Int.le_refl _

def extend (g : Addr t → Addr w) (z : Addr w) : Addr (t+1) → Addr w
  | .cons false x => g x
  | .cons true x => translate (g x) z

def choose : (t : Nat) → (Addr t → Addr w → Int) → Addr t → Addr w
  | 0, _ => fun _ => zeroAddr w
  | t+1, f =>
      let g := choose t (fun a => f (.cons false a))
      extend g (minimize w (score g (fun a => f (.cons true a))))

private theorem swap_right (x y z : Addr w) :
    translate (translate x z) y = translate (translate x y) z := by
  induction x with
  | nil => cases y; cases z; rfl
  | cons a x ih =>
    cases y with
    | cons b y =>
      cases z with
      | cons c z =>
        simp only [translate,ih]
        cases a <;> cases b <;> cases c <;> rfl

private theorem swap_left (x y z : Addr w) :
    translate x (translate y z) = translate (translate x y) z := by
  induction x with
  | nil => cases y; cases z; rfl
  | cons a x ih =>
    cases y with
    | cons b y =>
      cases z with
      | cons c z =>
        simp only [translate,ih]
        cases a <;> cases b <;> cases c <;> rfl

private theorem cancel (x z : Addr w) : translate (translate x z) z = x := by
  induction x with
  | nil => cases z; rfl
  | cons a x ih =>
    cases z with
    | cons c z =>
      simp only [translate,ih]
      cases a <;> cases c <;> rfl

theorem additive (f : Addr t → Addr w → Int) (x y : Addr t) :
    choose t f (translate x y) = translate (choose t f x) (choose t f y) := by
  induction x with
  | nil => cases y; exact (zero_translate w).symm
  | @cons t a x ih =>
    cases y with
    | cons b y =>
      rw [choose]
      cases a <;> cases b <;>
        simp only [translate,addBit,extend,ih,swap_left]
      · exact (swap_right ..).symm
      · rw [swap_right _ _ (choose _ _ y),cancel]

theorem origin (f : Addr t → Addr w → Int) :
    choose t f (zeroAddr t) = zeroAddr w := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih (fun a => f (.cons false a))

private theorem move (a b c : Int) : a + b - c = (a-c)+b := by omega

theorem charge (f : Addr t → Addr w → Int) :
    2^w * (addressSum t (fun a => f a (choose t f a)) - f (zeroAddr t) (zeroAddr w)) ≤
      addressSum t (fun a => addressSum w (f a)) - addressSum w (f (zeroAddr t)) := by
  induction t with
  | zero => simp [addressSum,choose,zeroAddr]
  | succ t ih =>
    let g := choose t (fun a => f (.cons false a))
    have left := ih (fun a => f (.cons false a))
    have right := average g (fun a => f (.cons true a))
    rw [addressSum,addressSum,zeroAddr,move,Int.mul_add,
      move]
    exact Int.add_le_add left right

theorem uniform (t : Nat) (f : Addr w → Int) :
    2^w * (addressSum t (fun a => f (choose t (fun _ => f) a)) - f (zeroAddr w)) ≤
      (2^t-1) * addressSum w f := by
  have h := charge (t:=t) (fun _ => f)
  rw [sum_const] at h
  rw [Int.sub_mul,Int.one_mul]
  exact h

end MSSC.Mask.Columns
