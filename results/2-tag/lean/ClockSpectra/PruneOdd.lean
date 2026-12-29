import ClockSpectra.PrunePairs
import ClockSpectra.CapParity

/-! In the erasing case the two productive coordinates suffice.
An odd determinant gives the required parity relation by Cayley–Hamilton. -/
namespace ClockSpectra.Prune
open Cost

private def bit (n : Nat) : Bool := decide (n % 2 = 1)

private theorem bit_add (m n : Nat) : bit (m+n) = (bit m ^^ bit n) := by
  have he : (m+n)%2 = (m%2+n%2)%2 := Nat.add_mod _ _ _
  unfold bit
  rw [he]
  rcases (show m%2=0 ∨ m%2=1 by omega) with h|h <;>
    rcases (show n%2=0 ∨ n%2=1 by omega) with g|g <;> rw [h,g] <;> decide

private theorem bit_mul (m n : Nat) : bit (m*n) = (bit m && bit n) := by
  unfold bit
  rw [Nat.mul_mod]
  rcases (show m%2=0 ∨ m%2=1 by omega) with h|h <;>
    rcases (show n%2=0 ∨ n%2=1 by omega) with g|g <;> rw [h,g] <;> decide

private theorem count_formula (F : Table (Fin 3)) (h : F 2 = []) (w : List (Fin 3)) :
    (w.flatMap F).length = w.count 0 * (F 0).length + w.count 1 * (F 1).length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.flatMap_cons,List.length_append,ih,List.count_cons,beq_iff_eq,Nat.add_mul]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> simp [h] <;> omega

private theorem recurrence (F : Table (Fin 3)) (h : F 2 = []) (w : List (Fin 3)) :
    parity (w.flatMap F) = ((bit (w.count 0) && parity (F 0)) ^^
     (bit (w.count 1) && parity (F 1))) := by
  change bit (w.flatMap F).length = _
  rw [count_formula F h w,bit_add,bit_mul,bit_mul]
  rfl

private theorem cayley : ∀ a b c d x y : Bool, ((a && d) ^^ (b && c)) = true →
    let u := (a && x) ^^ (b && y)
    let v := (c && x) ^^ (d && y)
    x = (((a ^^ d) && u) ^^ (true && ((a && u) ^^ (b && v)))) ∧
    y = (((a ^^ d) && v) ^^ (true && ((c && u) ^^ (d && v)))) := by decide

theorem odd_obstructed (P : Table (Fin 3)) (he : P 2 = [])
    (ho : ((P 0).count 0 * (P 1).count 1 + (P 0).count 1 * (P 1).count 0) % 2 = 1) :
    Cost.obstructed P = true := by
  have ht : bit ((P 0).count 0 * (P 1).count 1 + (P 0).count 1 * (P 1).count 0) = true :=
    decide_eq_true ho
  rw [bit_add,bit_mul,bit_mul] at ht
  have hc := cayley _ _ _ _ (r0 P 0) (r0 P 1) ht
  let s := bit ((P 0).count 0) ^^ bit ((P 1).count 1)
  have hs : s ∈ [false,true] := by cases s <;> simp
  refine List.any_eq_true.mpr ⟨s,hs,List.any_eq_true.mpr ⟨true,by simp,List.all_eq_true.mpr ?_⟩⟩
  intro i _
  apply beq_iff_eq.mpr
  have h₂ (j) : r2 P j =
      ((bit ((P j).count 0) && r1 P 0) ^^ (bit ((P j).count 1) && r1 P 1)) := by
    unfold r2
    rw [List.flatMap_assoc]
    exact recurrence (fun k => (P k).flatMap P) (by simp [he]) (P j)
  have h₁ (j) : r1 P j =
      ((bit ((P j).count 0) && r0 P 0) ^^ (bit ((P j).count 1) && r0 P 1)) :=
    recurrence P he _
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rw [h₂,h₁,h₁]
    exact hc.1
  · rw [h₂,h₁,h₁]
    exact hc.2
  · simp [r0,r1,r2,he]

theorem unbounded_coupled (P : Table (Fin 3)) (he : P 2 = [])
    (hx : 1 ∈ P 0) (hy : 0 ∈ P 1) (hu : ¬ Bounded P [0])
    {m : Mask} {n : Nat} (h : TokenLength P m n) : m = zero := by
  have hu' : ¬ Bounded P [1] := fun hb => hu (bounded_closed hb hy)
  obtain ⟨w,_,hw⟩ := h
  have ht : ∀ i ∈ w, P i = [] := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact False.elim (hu' (bounded_letters.mp hw.1 _ (List.mem_flatMap.mpr ⟨0,hi,hx⟩)))
    · exact False.elim (hu (bounded_letters.mp hw.1 _ (List.mem_flatMap.mpr ⟨1,hi,hy⟩)))
    · exact he
  have hem : w.flatMap P = [] := List.flatMap_eq_nil_iff.mpr ht
  rw [hem] at hw
  funext j
  simpa [zero] using (hw.2 (List.replicate j false)).symm

end ClockSpectra.Prune
