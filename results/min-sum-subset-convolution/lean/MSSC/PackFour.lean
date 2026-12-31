import MSSC.PackMonomial

/-! Clear four positive denominators and minimize one integer.
The result bounds all four averages simultaneously. -/
namespace MSSC.Edition2.Binary
open Mask

structure Metric (w : Nat) where
  f : Addr w → Int
  nonneg : ∀ a, 0 ≤ f a
  pos : 0 < addressSum w f

namespace Metric
variable {w : Nat}

def total (s : Metric w) := addressSum w s.f

def other (b c d : Metric w) := b.total*c.total*d.total

def joint (a b c d : Metric w) (z : Addr w) :=
  a.f z * other b c d + b.f z * other c d a +
  c.f z * other d a b + d.f z * other a b c

theorem other_pos (a b c : Metric w) : 0 < other a b c :=
  Int.mul_pos (Int.mul_pos a.pos b.pos) c.pos

theorem rotate (a b c d : Metric w) : joint a b c d = joint b c d a := by
  funext z
  unfold joint
  omega

theorem joint_total (a b c d : Metric w) :
    addressSum w (joint a b c d) = 4*(a.total*other b c d) := by
  have eq (s : Metric w) : addressSum w s.f = s.total := rfl
  unfold joint
  simp only [Suffix.sum_add,Suffix.sum_right,eq]
  have hb : b.total * other c d a = a.total * other b c d := by unfold other; ac_rfl
  have hc : c.total * other d a b = a.total * other b c d := by unfold other; ac_rfl
  have hd : d.total * other a b c = a.total * other b c d := by unfold other; ac_rfl
  rw [hb,hc,hd]
  omega

theorem sum_pos (n : Nat) (f : Addr n → Int) (pos : ∀ x, 0 ≤ f x) :
    f (zeroAddr n) ≤ addressSum n f := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have left := ih (fun x => f (.cons false x)) (fun _ => pos _)
    have right := ih (fun x => f (.cons true x)) (fun _ => pos _)
    rw [zeroAddr,addressSum]
    exact Int.le_trans left (Int.le_add_of_nonneg_right (Int.le_trans (pos _) right))

def Good {t : Nat} (s : Metric w) (A : Addr t → Addr w) :=
  2^w * (addressSum t (fun z => s.f (A z)) - s.f (zeroAddr w)) ≤
    (2^t-1)*4*s.total

private theorem first (a b c d : Metric w) (t : Nat) :
    Good a (map (joint a b c d) t) := by
  let F := joint a b c d
  let A := map F t
  let L := other b c d
  let e := fun u => b.f u * other c d a + c.f u * other d a b + d.f u * other a b c
  have pos (x : Addr w) : 0 ≤ e x := by
    unfold e
    exact Int.add_nonneg (Int.add_nonneg
      (Int.mul_nonneg (b.nonneg _) (Int.le_of_lt (other_pos ..)))
      (Int.mul_nonneg (c.nonneg _) (Int.le_of_lt (other_pos ..))))
      (Int.mul_nonneg (d.nonneg _) (Int.le_of_lt (other_pos ..)))
  have total : addressSum t (fun z => F (A z)) =
      addressSum t (fun z => a.f (A z)) * L + addressSum t (fun z => e (A z)) := by
    rw [← Suffix.sum_right,← Suffix.sum_add]
    apply congrArg (addressSum t)
    funext z
    unfold F e L joint
    omega
  have rest : e (zeroAddr w) ≤ addressSum t (fun z => e (A z)) := by
    have eq : A (zeroAddr t) = zeroAddr w := Columns.origin _
    simpa only [eq] using sum_pos t (fun z => e (A z)) (fun _ => pos _)
  have at0 : F (zeroAddr w) = a.f (zeroAddr w)*L+e (zeroAddr w) := by
    unfold F e L joint
    omega
  have h : 2^w * (addressSum t (fun z => F (A z)) - F (zeroAddr w)) ≤
      (2^t-1) * addressSum w F := Columns.uniform t F
  have value : addressSum w F = 4*(a.total*L) := joint_total ..
  rw [total,at0,value] at h
  apply Int.le_of_mul_le_mul_right _ (other_pos b c d)
  change 2^w * (addressSum t (fun z => a.f (A z)) - a.f (zeroAddr w)) * L ≤
    ((2^t-1)*4*a.total)*L
  rw [Int.mul_assoc,Int.sub_mul,Int.mul_assoc _ a.total,Int.mul_assoc _ 4]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega)
    (Int.le_of_lt (Int.pow_pos (by decide)))) h

theorem all (a b c d : Metric w) (t : Nat) :
    let A := map (joint a b c d) t
    Good a A ∧ Good b A ∧ Good c A ∧ Good d A := by
  dsimp only
  refine ⟨first ..,?_,?_,?_⟩
  · rw [rotate a]; exact first ..
  · rw [rotate a,rotate b]; exact first ..
  · rw [rotate a,rotate b,rotate c]; exact first ..

end Metric
end MSSC.Edition2.Binary
