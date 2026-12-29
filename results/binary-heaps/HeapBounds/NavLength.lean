import HeapBounds.Fixed
import HeapBounds.Contraction

/-! The active child receives one letter on every step. Across both
children the only high final letter can be the last emitted letter. -/
namespace HeapBounds.Upper.Nav
open Truncation Truncation.Routing Finset
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option Elab.async false


def lastHigh : Word → ℝ
  | [] => 0
  | b :: w => if w = [] then (if b then 1 else 0) else lastHigh w

theorem snoc (u : Word) (b : Bool) : lastHigh (u ++ [b]) = (if b then 1 else 0) := by
  induction u with
  | nil => simp [lastHigh]
  | cons x u h => simp [lastHigh,h]

def signal (m : ℕ) (w u : Word) :=
  if w = [] then lastHigh u else ph m + (1 - ph m) * lastHigh w

@[simp] theorem emptySignal (m : ℕ) (u : Word) : signal m [] u = lastHigh u := by simp [signal]

theorem upper (m : ℕ) (u w : Word) :
    signal m (true::w) u = signal m w (u ++ [true]) := by
  cases w <;> simp [signal,lastHigh,snoc]

theorem lower (m : ℕ) (u w : Word) :
    signal m (false::w) u = ph m * signal m w (u ++ [true]) +
      2 * pl m * signal m w (u ++ [false]) := by
  cases w with
  | nil => simp [signal,lastHigh,snoc]
  | cons b w =>
    simp only [signal,List.cons_ne_nil,ite_false,lastHigh]
    rw [← add_mul,ph_pl,one_mul]

def affine (A B C : ℝ) (w : Word) : ℝ := A + B * w.length + C * lastHigh w

def expense (m : ℕ) (A B C : ℝ) (w : Word) :=
  scan m w (fun z => affine A B C z.2)

theorem reduced (m : ℕ) (A B C : ℝ) (w u v : Word) :
    expense m A B C (false::w) (true,u) + expense m A B C (false::w) (false,v) =
    ph m * (expense m A B C w (true,u ++ [true]) + expense m A B C w (false,v)) +
    pl m * (expense m A B C w (true,u ++ [false]) + expense m A B C w (false,v) +
      (expense m A B C w (true,v) + expense m A B C w (false,u ++ [false]))) := by
  simp only [expense,scan,next,emit,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem active (m : ℕ) (A B C : ℝ) (w u v : Word) (hv : lastHigh v = 0) :
    expense m A B C w (true,u) + expense m A B C w (false,v) =
    2*A + B*((u.length:ℝ) + v.length + w.length) + C * signal m w u := by
  induction w generalizing u v with
  | nil =>
    simp only [expense,affine,scan,emptySignal,hv,List.length_nil,Nat.cast_zero]
    ring
  | cons b w ih =>
    cases b
    · rw [reduced,ih _ v hv,ih _ v hv,ih v _ (by simp [snoc]),lower]
      have aux : signal m w v = signal m w (u ++ [false]) := by simp [signal,hv,snoc]
      rw [aux]
      simp only [List.length_append,List.length_cons,List.length_nil,zero_add,Nat.cast_add,Nat.cast_one]
      rw [show ph m = 1 - 2 * pl m by linarith only [ph_pl m]]
      ring
    · change expense m A B C w (true,u ++ [true]) + expense m A B C w (false,v) = _
      rw [ih _ _ hv,upper]
      simp only [List.length_append,List.length_cons,List.length_nil,zero_add,Nat.cast_add,Nat.cast_one]
      ring

theorem route_affine (m : ℕ) (A B C : ℝ) (w : Word) :
    2 * route m (affine A B C) w =
      2*A+B*(1+w.length)+C*(ph m+(1-ph m)*lastHigh w) := by
  have h := active m A B C (false::w) [] [] rfl
  have l : lastHigh (false :: w) = lastHigh w := by cases w <;> simp [lastHigh]
  simp only [expense,signal,List.cons_ne_nil,ite_false,l,List.length_nil,List.length_cons,
    Nat.cast_zero,Nat.cast_add,Nat.cast_one] at h
  unfold route
  linarith only [h]

end
end HeapBounds.Upper.Nav
