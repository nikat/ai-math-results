import MSSC.PackLeftScore

/-! On a valid donor the two changed colours occur equally often
on the mask. Their local weights may therefore be interchanged in
pairs without changing the total. -/
namespace MSSC.Edition2.Binary.Site
open Mask

def distinct : Local Bool := fun _ x y => !(x && y)
def blank : Local Bool := fun _ x y => !(x || y)
def outside (p : Local Bool) : Local Bool := fun d x y => !d && p d x y
def inside (p : Local Bool) : Local Bool := fun d x y => d && p d x y

theorem partition {m : Nat} (p : Local Bool) (D X Y : Addr m) :
    hits (outside p) D X Y + hits (inside p) D X Y = hits p D X Y := by
  induction D with
  | nil => cases X; cases Y; rfl
  | cons d D ih =>
    cases X with
    | cons x X =>
      cases Y with
      | cons y Y =>
        have := ih X Y
        rw [hits,hits,hits,outside,inside]
        cases d <;> simp <;> omega

def colour (p : Local Bool) (off on : Nat) :=
  times (mark (outside p) off) (mark (inside p) on)

def blankWeight (i j l : Nat) := if i+l ≤ 0 then 1 else j*(i+l)

def donorSite (i j l : Nat) : Local Nat :=
  times (times (check distinct) (mark blank (blankWeight i j l)))
    (times (colour fst (2*(i*i)) (2*(i*l))) (colour snd (2*(l*l)) (2*(i*l))))

def donorWeight (i j l : Nat) :=
  (blankWeight i j l)^j * ((2*(i*i))^i * (2*(l*l))^l)

def donorTest (i j l : Nat) {m : Nat} (D X Y : Addr m) :=
  prod (check distinct) D X Y == 1 && hits blank D X Y == j &&
    weight X == i && weight Y == l &&
    hits (inside fst) D X Y == hits (inside snd) D X Y

theorem donor_formula (i j l : Nat) :
    (⟨factor (donorSite i j l) false,factor (donorSite i j l) true⟩ : Weights) =
    donor i j l := by
  unfold donor
  split
  next h =>
    have a : i = 0 := by omega
    have b : l = 0 := by omega
    subst i; subst l
    rfl
  next h =>
    simp [factor,donorSite,h,blankWeight,check,distinct,blank,times,mark,colour,outside,
      inside,fst,snd]
    omega

private theorem paired_weight {a b c k u v : Nat} (h : c*c = a*b) :
    a^u*c^k*(b^v*c^k) = a^(u+k)*b^(v+k) := by
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_mul_mul_comm (a^u) (c^k) (b^v) (c^k),
    ← Nat.mul_pow,h,Nat.mul_pow]
  ac_rfl

theorem donor_le (i j l : Nat) (D : Addr (i+j+l)) :
    pairs (donorTest i j l D) * ↑(donorWeight i j l) ≤ (donor i j l).score D := by
  rw [← donor_formula]
  apply count_le
  intro X Y h
  simp only [donorTest,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ok,zero⟩,x⟩,y⟩,eq⟩ := h
  have xh := partition fst D X Y
  have yh := partition snd D X Y
  rw [fst_count,x,eq] at xh
  rw [snd_count,y] at yh
  have identity : (2*(i*l))*(2*(i*l)) = (2*(i*i))*(2*(l*l)) := by ac_rfl
  simp only [donorSite,colour,prod_times,prod_mark,ok,Nat.one_mul,zero,eq]
  rw [paired_weight identity,xh,yh]
  rfl

end MSSC.Edition2.Binary.Site
