import DualColoring.UpdateRAM
import DualColoring.CellBits
import DualColoring.CliqueCell
import DualColoring.Decision

/-!
# Selecting cached roots with a graph-independent schedule

Scan all earlier roots once for each slot. A Boolean pair chooses between
the current root and the running result. The initial value one gives the
identity multiplier for inactive slots. Such slots may be retained in
the substitution schedule without changing the induced endomorphism.
-/

namespace DualColoring.RAM
open Lean.Grind Lean.Grind.Semiring Square Substitution

variable {G : Graph} {v N t : Nat} {R : Type} [CommSemiring R]

def choose (J : Slots G v N t) (i u : Nat) : Bool :=
  decide (i ∈ J.active ∧ slotLeaf J i = u)

def previous (J : Slots G v N t) (x : Nat → R) (i : Nat) :=
  if i ∈ J.active then x (slotLeaf J i) else 1

theorem pad (P : Presentation Nat R) (indices : List Nat) (nd : indices.Nodup)
    (small : ∀ j ∈ indices, j < t) (b d : Nat → R)
    (units : ∀ j ∈ indices, b j * b j = 1)
    (eq : ∀ j, d j = if j ∈ indices then b j else 1) :
    P.factor indices b = P.factor (List.range t) d := by
  have all : ∀ j ∈ List.range t, d j * d j = 1 := by
    intro j _
    rw [eq]
    split
    · exact units _ ‹_›
    · exact one_mul _
  apply P.ext_endo (P.factor_end indices b) (P.factor_end _ d)
  intro j
  rw [P.factor_generator indices b nd units j,
    P.factor_generator _ d List.nodup_range all j, eq]
  by_cases hj : j ∈ indices
  · rw [if_pos hj, if_pos hj, if_pos (List.mem_range.mpr (small j hj))]
  · rw [if_neg hj, if_neg hj, mul_one]
    split <;> rfl

variable {Ω F : Type} [CommSemiring F] {ct : ∀ a : F, a+a=0}
variable {A : Mem Ω F} {x : Ω → Nat → (tower ct t).carrier}

private theorem blend_eq (ct : ∀ a : F, a+a=0) (t : Nat) (b : Bool)
    (y z : (tower ct t).carrier) :
    (if b then y else z) =
      (tower ct t).model.emb (bit (b == true)) * y +
      (tower ct t).model.emb (bit (b == false)) * z := by
  cases b <;> simp [bit, (tower ct t).model.one, (tower ct t).model.zero,
    zero_mul, one_mul, add_zero, add_comm (0 : (tower ct t).carrier)]

private theorem blend {f g : Ω → (tower ct t).carrier}
    (hf : Stored ct t A f) (hg : Stored ct t A g) (b : Ω → Bool)
    (bits : ∀ c : Bool, A.Has (fun w => bit (b w == c))) :
    Build A (3 * 2^t) (fun B => Stored ct t B (fun w => if b w then f w else g w)) := by
  rw [show (3 : Nat) * 2^t = 2^t + (2^t + 2^t) by omega]
  simp only [blend_eq ct t]
  refine (hf.scale (bits true)).bind fun _ e h => ?_
  refine ((hg.mono e).scale ((bits false).mono e)).bind fun _ e' h' => ?_
  exact (h.mono e').add h'

private def partialRoot (J : Slots G v N t) (x : Nat → R) (i u : Nat) :=
  if i ∈ J.active ∧ slotLeaf J i < u then x (slotLeaf J i) else 1

private theorem partial_succ (J : Slots G v N t) (x : Nat → R) (i u : Nat) :
    partialRoot J x i (u+1) =
      if choose J i u then x u else partialRoot J x i u := by
  by_cases hi : i ∈ J.active
  · by_cases e : slotLeaf J i = u
    · simp [partialRoot, choose, hi, e]
    · have lt : slotLeaf J i < u+1 ↔ slotLeaf J i < u := by omega
      simp [partialRoot, choose, hi, e, lt]
  · simp [partialRoot, choose, hi]

private theorem partial_done (J : Slots G v N t) (x : Nat → R) (i : Nat) :
    partialRoot J x i v = previous J x i := by
  by_cases hi : i ∈ J.active
  · have lt : slotLeaf J i < v := J.below i hi
    simp [partialRoot, previous, hi, lt]
  · simp [partialRoot, previous, hi]

theorem select {G : Ω → Graph} (J : ∀ w, Slots (G w) v N t) (i : Nat)
    (cache : ∀ u, u < v → Stored ct t A (fun w => x w u))
    (sel : ∀ u, u < v → ∀ b : Bool, A.Has (fun w => bit (choose (J w) i u == b))) :
    Build A (v * (3 * 2^t)) (fun B => Stored ct t B (fun w => previous (J w) (x w) i)) := by
  simp only [← partial_done]
  suffices scan : ∀ u ≤ v, Build A (u * (3 * 2^t))
      (fun B => Stored ct t B (fun w => partialRoot (J w) (x w) i u)) from scan v (Nat.le_refl _)
  intro u
  induction u with
  | zero =>
    intro _
    simp only [Nat.zero_mul, partialRoot, Nat.not_lt_zero, and_false, ↓reduceIte]
    exact Build.pure (Stored.constant A 1)
  | succ u ih =>
    intro hu
    have h : u < v := hu
    rw [Nat.succ_mul]
    simp only [partial_succ]
    refine (ih (Nat.le_of_lt h)).bind fun _ e p => ?_
    exact blend ((cache _ h).mono e) p (fun w => choose (J w) i u) (fun c => (sel u h c).mono e)

end DualColoring.RAM
