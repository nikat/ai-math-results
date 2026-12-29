import ClockSpectra.EqualAffineSpelling

/-! Signed words in the normalized generators. A word carries its
exponents, twice its oriented area, and its signed token length. -/
namespace ClockSpectra.EqualAffine
open Same

structure Inverse (P : Rules) : Prop extends Layout P where
  vanish : K P = 0
  odd : delta P%2 = 1

namespace Relation
inductive Word where
  | h | hi
  | t (i : Int)
  | cat (u v : Word)
open Word

instance : Mul Word := ⟨cat⟩
instance : One Word := ⟨t 0⟩

def rev : Word → Word
  | h => hi
  | hi => h
  | t i => t (-i)
  | cat u v => rev v * rev u

def x : Word → Int
  | h => 1
  | hi => -1
  | t _ => 0
  | cat u v => x u + x v

def y : Word → Int
  | h | hi => 0
  | t i => i
  | cat u v => y u + y v

def area : Word → Int
  | cat u v => area u + area v + (x u * y v - y u * x v)
  | _ => 0

def size (P : Rules) (w : Word) := (1+offset P true)*x w + y w
def ev (P : Rules) : Word → Act
  | h => U P ⋆ T (-delta P)
  | hi => T (delta P) ⋆ Uinv P
  | t i => T i
  | cat u v => ev P u ⋆ ev P v

def ad (v w : Word) := v*w*rev v
def comm (u v : Word) := ad u v * rev v

@[simp] theorem x_cat (u v : Word) : x (u*v) = x u+x v := rfl
@[simp] theorem y_cat (u v : Word) : y (u*v) = y u+y v := rfl
@[simp] theorem area_cat (u v : Word) :
    area (u*v) = area u + area v + (x u * y v - y u * x v) := rfl
@[simp] theorem size_cat (P : Rules) (u v : Word) : size P (u*v) = size P u+size P v := by
  simp [size];grind
@[simp] theorem ev_cat (P : Rules) (u v : Word) : ev P (u*v) = ev P u ⋆ ev P v := rfl
@[simp] theorem ev_one (P : Rules) : ev P 1 = id := T_zero
@[simp] theorem ev_t (P : Rules) (i : Int) : ev P (t i) = T i := rfl

@[simp] theorem rev_rev (w : Word) : rev (rev w) = w := by
  induction w <;> simp [rev,show ∀ u v : Word, u*v = cat u v from fun _ _ => rfl, *]

@[simp] theorem x_rev (w : Word) : x (rev w) = -x w := by
  induction w <;> simp [rev,x, *] <;> omega
@[simp] theorem y_rev (w : Word) : y (rev w) = -y w := by
  induction w <;> simp [rev,y, *] <;> omega
@[simp] theorem area_rev (w : Word) : area (rev w) = -area w := by
  induction w <;> simp [rev,area, *] <;> grind
@[simp] theorem size_rev (P : Rules) (w : Word) : size P (rev w) = -size P w := by
  simp [size];grind

@[simp] theorem x_ad (u v : Word) : x (ad u v) = x v := by simp [ad];omega
@[simp] theorem y_ad (u v : Word) : y (ad u v) = y v := by simp [ad];omega
@[simp] theorem size_ad (P : Rules) (u v : Word) : size P (ad u v) = size P v := by simp [size]
@[simp] theorem area_ad (u v : Word) :
    area (ad u v) = area v + 2*(x u*y v-y u*x v) := by simp [ad];grind
@[simp] theorem x_comm (u v : Word) : x (comm u v) = 0 := by simp [comm];omega
@[simp] theorem y_comm (u v : Word) : y (comm u v) = 0 := by simp [comm];omega
@[simp] theorem area_comm (u v : Word) :
    area (comm u v) = 2*(x u*y v-y u*x v) := by simp [comm];grind

variable {P : Rules}

theorem signed (d : Inverse P) (w : Word) : Signed P (ev P w) (size P w) := by
  have ht := d.signed_T d.vanish d.odd
  obtain ⟨ha,hb⟩ := d.signed_U d.vanish d.odd
  induction w with
  | h =>
    have he := ha.mul (ht (-delta P))
    rw [show size P h = 1 + offset P false + -delta P by simp [size,x,y,delta];omega]
    exact he
  | hi =>
    rw [show size P hi = delta P + -(1+offset P false) by simp [size,x,y,delta];omega]
    exact (ht _).mul hb
  | t i => simpa [size,x,y] using ht i
  | cat u v ih jh => rw [← show u*v = cat u v from rfl,size_cat];exact ih.mul jh

theorem cancel (d : Inverse P) (w : Word) : ev P w ⋆ ev P (rev w) = id := by
  obtain ⟨ha,hb⟩ := d.inverse d.vanish
  induction w with
  | h =>
    change (U P ⋆ T (-delta P)) ⋆ (T (delta P) ⋆ Uinv P) = id
    rw [Same.assoc,← Same.assoc (T _),T_add,show -delta P + delta P = 0 by omega,
      T_zero,Same.left_id,ha]
  | hi =>
    change (T (delta P) ⋆ Uinv P) ⋆ (U P ⋆ T (-delta P)) = id
    rw [Same.assoc,← Same.assoc (Uinv P),hb,Same.left_id,T_add,
      show delta P + -delta P = 0 by omega,T_zero]
  | t i => rw [rev,ev_t,ev_t,T_add,show i+ -i=0 by omega,T_zero]
  | cat u v ih jh =>
    rw [rev,ev,ev_cat,Same.assoc,← Same.assoc (ev P v),jh,Same.left_id,ih]

theorem cancel' (d : Inverse P) (w : Word) : ev P (rev w) ⋆ ev P w = id := by
  simpa using cancel d (rev w)

theorem act_cancel (d : Inverse P) (w : Word) (p : Mask) : ev P (rev w) (ev P w p) = p :=
  congrFun (cancel d w) p

theorem act_cancel' (d : Inverse P) (w : Word) (p : Mask) : ev P w (ev P (rev w) p) = p :=
  congrFun (cancel' d w) p

theorem true_comm (d : Inverse P) {u v : Word} (he : ev P u ⋆ ev P v = ev P v ⋆ ev P u) :
    ev P (comm u v) = id := by
  rw [comm,ad,ev_cat,ev_cat,ev_cat,he,Same.assoc (ev P v) (ev P u),cancel d,Same.right_id,cancel d]

def J (P : Rules) := h * t (-delta P)
def up (P : Rules) : Word → Word
  | h => J P
  | hi => rev (J P)
  | t i => t (2*i)
  | cat u v => up P u * up P v

@[simp] theorem up_cat (P : Rules) (u v : Word) : up P (u*v) = up P u * up P v := rfl
@[simp] theorem up_rev (P : Rules) (w : Word) : up P (rev w) = rev (up P w) := by
  induction w <;> simp [up,rev, *] <;> omega
@[simp] theorem up_ad (P : Rules) (u v : Word) :
    up P (ad u v) = ad (up P u) (up P v) := by simp [ad]
@[simp] theorem x_up (P : Rules) (w : Word) : x (up P w) = x w := by
  induction w <;> simp [up,J,x, *]
@[simp] theorem y_up (P : Rules) (w : Word) : y (up P w) = 2*y w-delta P*x w := by
  induction w <;> simp [up,J,x,y, *] <;> grind

theorem lifted (d : Inverse P) (w : Word) (p : Mask) :
    ev P (up P w) (prepend false p) = prepend false (ev P w p) := by
  have ht (i : Int) (q : Mask) : T (2*i) (prepend false q) = prepend false (T i q) := by
    rw [T_step,show digit (2*i) = false by simp [digit],
      show Same.carry (2*i) false = i by simp [Same.carry]]
    rfl
  have hu (q : Mask) : ev P (J P) (prepend false q) = prepend false (ev P h q) := by
    rw [J,ev_cat,ev_t,ev,Same.assoc,T_add,show -delta P+ -delta P = 2*(-delta P) by omega]
    change T _ (U P (prepend false q)) = _
    rw [d.normal]
    exact ht _ _
  induction w generalizing p with
  | h => exact hu p
  | hi =>
    have hv := hu (ev P (rev h) p)
    rw [act_cancel' d] at hv
    rw [up,← hv,act_cancel d];rfl
  | t i => exact ht i p
  | cat u v ih jh => rw [up,ev_cat,prod,ih,jh];rfl

theorem fixed_side (d : Inverse P) (w : Word) (p : Mask) :
    ev P (up P w) (prepend true p) 0 = true := by
  let q := ev P (up P w) (prepend true p)
  obtain ⟨b,r,hq⟩ := split_input q
  cases b
  · have he := lifted d (rev w) r
    rw [up_rev,← hq,show q = _ from rfl,act_cancel d] at he
    exact False.elim (Bool.false_ne_true (congrFun he 0).symm)
  · exact congrFun hq 0

end Relation
end ClockSpectra.EqualAffine
