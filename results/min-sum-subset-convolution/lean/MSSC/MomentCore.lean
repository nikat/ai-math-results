import MSSC.DonorMemory
import MSSC.BundleRetry

/-! Signed payloads on a cell. A moving report contributes the payload
of the shifted donor, and every genuine hit occurs once per element of
the kernel. This also covers zero and negative residuals. -/
namespace MSSC.RAM.Flow.MomentK
open Covering Covering.Join Mixed ExactFilter

abbrev Payload (n : Nat) := Index n → Index n → Index n → Int

variable {α δ : Type}

theorem sum_perm {xs ys : List α} (p : xs.Perm ys) (f : α → Int) :
    (xs.map f).sum = (ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem sum_filter (xs : List α) (test : α → Bool) (f : α → Int) :
    ((xs.filter test).map f).sum = (xs.map fun x => if test x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons,← ih]
    cases test a <;> simp

theorem sum_flat (xs : List α) (ys : α → List δ) (f : δ → Int) :
    ((xs.flatMap ys).map f).sum = (xs.map fun x => ((ys x).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem sum_pair_add (xs : List α) (f g : α → Int) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem sum_flip (xs : List α) (ys : List δ) (f : α → δ → Int) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Int.zero_add] at *; exact ih
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [sum_pair_add]

variable {n : Nat} (D : MapSpec n) (r : Roles) (V : Nat) (X Y Z : Table n) (P : Payload n)

def point (a : Mask.Addr D.bits) (z : Label n) :=
  let E := donor D a z
  if D.valid E && hit V (X E+Y z.2-Z z.1) then P E z.2 z.1 else 0

def move (a : Mask.Addr D.bits) (z : Label n) :=
  if retain D a V X Y Z z then P (donor D a z) z.2 z.1 else 0

def original (z : Label n) :=
  let E := other z.1 z.2
  if hit V (X E+Y z.2-Z z.1) then P E z.2 z.1 else 0

theorem point_eq (z : Label n) (valid : D.valid (other z.1 z.2) = true) :
    ((addresses D.bits).map fun a => point D V X Y Z P a z).sum =
      (D.kernel z.2 : Int) * original V X Y Z P z +
      ((addresses D.bits).map fun a => move D V X Y Z P a z).sum := by
  unfold MapSpec.kernel
  induction addresses D.bits with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases ha : D.fixed z.2 a
    · have eq : donor D a z = other z.1 z.2 := (D.first_eq _ _ _).mpr ha
      simp only [point,move,original,retain,ha,eq,valid,Bool.true_and]
      simp [Int.add_mul]
      omega
    · simp only [point,move,retain,ha,not_false_eq_true,true_and,
        Bool.and_eq_true,decide_eq_true_eq]
      simp
      omega

def gross (ts : List (Cut n)) :=
  ((addresses D.bits).map fun a => ((recipients r ts).map (point D V X Y Z P a)).sum).sum

def deduction (ts : List (Cut n)) :=
  ((addresses D.bits).map fun a => ((recipients r ts).map (move D V X Y Z P a)).sum).sum

theorem corrected (ts : List (Cut n)) (J : Index n) (fit : D.Fits r ts J) :
    gross D r V X Y Z P ts - deduction D r V X Y Z P ts =
      (D.kernel J : Int) * ((recipients r ts).map (original V X Y Z P)).sum := by
  unfold gross deduction
  rw [sum_flip _ _ (point D V X Y Z P),sum_flip _ _ (move D V X Y Z P)]
  induction ts with
  | nil => simp [recipients]
  | cons t ts ih =>
    obtain ⟨valid,agree⟩ := fit t List.mem_cons_self
    have hd : D.valid (other (recipient r t).1 (recipient r t).2) = true := by
      rw [recipient_left]
      exact valid
    have hk : D.kernel (recipient r t).2 = D.kernel J := MapSpec.kernel_eq agree
    have tail := ih (fun x h => fit x (List.mem_cons_of_mem _ h))
    rw [show recipients r (t::ts) = recipient r t :: recipients r ts by rfl]
    simp only [List.map_cons,List.sum_cons,point_eq D V X Y Z P _ hd,hk,Int.mul_add]
    omega

end MSSC.RAM.Flow.MomentK
