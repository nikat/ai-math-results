import MSSC.PackSites

/-! Membership quotas and the two simpler mask scores. A right
record has X equal to its second set and Y equal to its auxiliary
subset. A kernel witness uses an empty auxiliary subset. -/
namespace MSSC.Edition2.Binary.Site
open Mask

def fst : Local Bool := fun _ x _ => x
def snd : Local Bool := fun _ _ y => y
def neg (p : Local Bool) : Local Bool := fun d x y => !(p d x y)

theorem complement (p : Local Bool) {m : Nat} (D X Y : Addr m) :
    hits (neg p) D X Y + hits p D X Y = m := by
  induction D with
  | nil => cases X; cases Y; rfl
  | cons d D ih =>
    cases X with
    | cons x X =>
      cases Y with
      | cons y Y =>
        have := ih X Y
        rw [hits,hits,neg]
        cases p d x y <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_false,
          Bool.toNat_true] <;> omega

theorem fst_count {m : Nat} (D X Y : Addr m) : hits fst D X Y = weight X := by
  induction D with
  | nil => cases X; cases Y; rfl
  | cons d D ih =>
    cases X; cases Y
    rw [hits,weight_cons,ih,fst,Nat.add_comm]

theorem snd_count {m : Nat} (D X Y : Addr m) : hits snd D X Y = weight Y := by
  induction D with
  | nil => cases X; cases Y; rfl
  | cons d D ih =>
    cases X; cases Y
    rw [hits,weight_cons,ih,snd,Nat.add_comm]

def choices : Local Bool := fun d x y => !y || (d && !x)

def rightTest {m : Nat} (D X Y : Addr m) := prod (check choices) D X Y == 1

theorem right_le {m : Nat} (D : Addr m) : pairs (rightTest D) ≤ right.score D := by
  have h := count_le (check choices) D (rightTest D) 1 fun _ _ hx => eq_of_beq hx
  rw [Int.natCast_one,Int.mul_one] at h
  exact h

def contains : Local Bool := fun d x y => !y && (!d || x)

def inWeight (i j l : Nat) := if i+j+l ≤ 0 then 1 else j

def kernelSite (i j l : Nat) : Local Nat :=
  times (check contains) (times (mark (neg fst) (2*(i+l))) (mark fst (inWeight i j l)))

def kerWeight (i j l : Nat) := (2*(i+l))^(i+l)*(inWeight i j l)^j

def kernelTest (j : Nat) {m : Nat} (D X Y : Addr m) :=
  prod (check contains) D X Y == 1 && weight X == j

theorem kernel_formula (i j l : Nat) :
    (⟨factor (kernelSite i j l) false,factor (kernelSite i j l) true⟩ : Weights) =
    kernel i j l := by
  unfold kernel
  split
  next h =>
    have a : i = 0 := by omega
    have b : j = 0 := by omega
    have c : l = 0 := by omega
    subst i; subst j; subst l
    rfl
  next h =>
    simp [factor,kernelSite,inWeight,h,check,contains,times,mark,fst,neg]

theorem kernel_le (i j l : Nat) (D : Addr (i+j+l)) :
    pairs (kernelTest j D) * ↑(kerWeight i j l) ≤ (kernel i j l).score D := by
  rw [← kernel_formula]
  apply count_le
  intro X Y h
  simp only [kernelTest,Bool.and_eq_true,beq_iff_eq] at h
  have cap := complement fst D X Y
  rw [fst_count,h.2] at cap
  rw [kernelSite,prod_times,prod_times,h.1,Nat.one_mul,prod_mark,prod_mark,
    fst_count,h.2,show hits (neg fst) D X Y = i+l by omega]
  rfl

end MSSC.Edition2.Binary.Site
