import MSSC.PackWalshSign

/-! A linear address map pulls every output character back to one
address character. No rank or injectivity assumption is used. -/
namespace MSSC.Pack.Walsh
open Covering Mask RAM.Flow
variable {n t : Nat}

def character : {t : Nat} → Addr t → Addr t → Int
  | _, .nil, .nil => 1
  | _, .cons b s, .cons c a => sign (b && c) * character s a

def dual : (t : Nat) → (Addr t → Int) → Addr t
  | 0, _ => .nil
  | t+1, f => .cons (decide (f (.cons true (zeroAddr t)) = -1))
    (dual t (fun a => f (.cons false a)))

theorem add_zero (a : Addr t) : translate (zeroAddr t) a = a := by
  induction a with
  | nil => rfl
  | cons b a ih => simp [translate,zeroAddr,addBit,ih]

theorem dual_spec (f : Addr t → Int) (binary : ∀ a, f a = 1 ∨ f a = -1)
    (hom : ∀ a b, f (translate a b) = f a * f b) (a : Addr t) :
    character (dual t f) a = f a := by
  induction t with
  | zero =>
    cases a
    have e : f .nil = f .nil * f .nil := hom .nil .nil
    rcases binary .nil with h|h
    · exact h.symm
    · rw [h] at e; contradiction
  | succ t ih =>
    have g := ih (fun a => f (.cons false a)) (fun a => binary _)
      (fun a b => hom (.cons false a) (.cons false b))
    cases a with
    | cons b a =>
      rw [dual,character,g]
      cases b with
      | false => simp [sign]
      | true =>
        have e : sign (decide (f (.cons true (zeroAddr t)) = -1) && true) =
            f (.cons true (zeroAddr t)) := by
          rcases binary (.cons true (zeroAddr t)) with h|h <;> simp [sign,h]
        rw [e,← hom]
        simp [translate,add_zero,addBit]

def frequency (D : Addr t → Fin n → Bool) (p : Index n) :=
  LetterK.address t (dual t (fun a => phase (bitsOf p) (D a)))

theorem pullback (D : Addr t → Fin n → Bool) (lin : LinearMask D) (p : Index n) (a : Addr t) :
    character (LetterK.decode t (frequency D p)) a = phase (bitsOf p) (D a) := by
  rw [frequency,LetterK.decode_address]
  exact dual_spec (fun b => phase (bitsOf p) (D b)) (fun b => phase_binary ..)
    (fun b c => by rw [show D (translate b c) = toggle (D b) (D c) from
      funext (lin b c),phase_add]) a

open scoped Classical

theorem orthogonal_shift (s x y z : Fin n → Bool) :
    accum (OrbitK.reps s) (fun p => phase (bitsOf p) x * phase (bitsOf p) y * phase (bitsOf p) z) =
      if ∀ i, s i = true → y i = addBit (x i) (z i) then (2:Int)^OrbitK.wt s else 0 := by
  have eq : (∀ i, s i = true → toggle (toggle x y) z i = false) ↔
      (∀ i, s i = true → y i = addBit (x i) (z i)) := by
    have p : ∀ i, toggle (toggle x y) z i = false ↔ y i = addBit (x i) (z i) := by
      intro i
      unfold toggle
      cases x i <;> cases y i <;> cases z i <;> decide
    simp only [p]
  simpa only [phase_add,eq] using orthogonal s (toggle (toggle x y) z)

end MSSC.Pack.Walsh
