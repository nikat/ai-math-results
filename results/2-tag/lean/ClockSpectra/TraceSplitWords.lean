import ClockSpectra.TraceOdd

/-!
# Critical cross-pair with both pairs of copies split

The copier has label 2. Each child of a product has exactly the same
source counts as the other child, in reverse order from its parent.
In particular an odd-length expanded product has children of opposite
length parity after expansion, precluding an input-independent mask.
-/
namespace ClockSpectra.Trace.SplitDouble

structure Pattern (P : Rules) : Prop where
  copy : P 2 = [2]
  aa : (P 0).count 0 = 0
  ab : (P 0).count 1 = 2
  ba : (P 1).count 0 = 2
  bb : (P 1).count 1 = 0
  left : (stripe false (P 0)).count 1 = 1
  right : (stripe false (P 1)).count 0 = 1

variable {P : Rules} {w : Word} {m : Mask}

def child (P : Rules) (w : Word) (x : Bool) := stripe x (w.flatMap P)

private def reversed : Side := fun k l x y => x = l ∧ y = k

theorem Pattern.children (h : Pattern P) (w : Word) (x : Bool) :
    (child P w x).count 0 = w.count 1 ∧ (child P w x).count 1 = w.count 0 := by
  have law : StripeLaw P reversed := by
    intro i y
    unfold reversed
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · have he := Binary.count_stripe 0 (P 0)
      have hf := Binary.count_stripe 1 (P 0)
      rw [h.aa] at he
      rw [h.ab,h.left] at hf
      have := h.left
      change _ = 0 ∧ _ = 1
      cases y <;> omega
    · have he := Binary.count_stripe 0 (P 1)
      have hf := Binary.count_stripe 1 (P 1)
      rw [h.ba,h.right] at he
      rw [h.bb] at hf
      have := h.right
      change _ = 1 ∧ _ = 0
      cases y <;> omega
    · rw [h.copy]; cases y <;> exact ⟨rfl,rfl⟩
  exact product_law law (by unfold Additive reversed; constructor <;> intros <;> omega) w x

theorem Pattern.extras (h : Pattern P) :
    extraA P = 1 + (P 0).count 2 ∧ extraB P = 1 + (P 1).count 2 := by
  have he := length_counts (P 0)
  have hf := length_counts (P 1)
  rw [h.aa,h.ab] at he
  rw [h.ba,h.bb] at hf
  unfold extraA extraB
  omega

theorem Pattern.expansion (h : Pattern P) (w : Word) :
    (w.flatMap P).length = w.length + extraA P*w.count 0 + extraB P*w.count 1 := by
  have he := length_counts (P 0)
  have hf := length_counts (P 1)
  rw [h.aa,h.ab] at he
  rw [h.ba,h.bb] at hf
  have ht := h.extras
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.flatMap_cons,List.length_append,List.count_cons,
      List.length_cons,beq_iff_eq,Nat.mul_add]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      simp [-List.length_flatMap,h.copy] <;> omega

theorem step (hw : Realizes P (w.flatMap P) m) (x : Bool) :
    Realizes P ((child P w x).flatMap P) (shift m) := by
  unfold child
  rw [← sweep_stripe]
  exact realizes_step hw x

theorem Pattern.even (h : Pattern P) (hw : Realizes P (w.flatMap P) m) :
    2*(child P w false).length = (w.flatMap P).length := by
  have he : ((child P w false).flatMap P).length % 2 =
      ((child P w true).flatMap P).length % 2 := by
    have ht : parity ((child P w false).flatMap P) = parity ((child P w true).flatMap P) :=
      ((step hw false).2 []).trans ((step hw true).2 []).symm
    simp [parity,-List.length_flatMap] at ht
    omega
  rw [h.expansion,h.expansion,(h.children w false).1,(h.children w false).2,
    (h.children w true).1,(h.children w true).2] at he
  have := stripe_lengths (w.flatMap P)
  unfold child at he ⊢
  omega

theorem Pattern.flat (h : Pattern P) (hw : Realizes P (w.flatMap P) m) : m = zero := by
  funext n
  induction n generalizing w m with
  | zero =>
    have ht : parity (w.flatMap P) = m 0 := hw.2 []
    have he := h.even hw
    change m 0 = false
    rw [← ht]
    simp [parity,-List.length_flatMap]
    omega
  | succ n ih => exact ih (step hw false)

end ClockSpectra.Trace.SplitDouble
