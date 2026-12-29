import ClockSpectra.Third
import ClockSpectra.Interleaving

/-! Small-cap upper certificates valid independently of the cap. -/
namespace ClockSpectra.Cost

abbrev Rules := Table (Fin 3)

private theorem every {p : Fin 3 → Bool} (h : [0,1,2].all p = true) : ∀ i, p i = true :=
  fun i => List.all_eq_true.mp h i ((by decide : ∀ i : Fin 3, i ∈ [0,1,2]) i)

def thirdTest (P : Rules) : Bool :=
  [0,1,2].all fun i => !(shear P (P i)) && (transfer P (second P) (P i) == parity (P i))

theorem third_case (P : Rules) (h : thirdTest P = true) {m : Mask} {n : Nat}
    (ht : TokenLength P m n) : m = zero := by
  have gen := every h
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at gen
  have hz := (shear_character P).ext_sweep (zero_character P) (fun i => (gen i).1)
  have hu : NoChildShear P := fun x w y => hz y (sweep P x w)
  have hp := (third_char hu).ext_sweep (parity_character P) (fun i => (gen i).2)
  have aux {k} (hs : spectrum P k) : k 1 = false := by
    obtain ⟨w,hw⟩ := hs
    rw [← show parity (sweep P false w) = k 1 from hw.2 [false], ← hp]
    have eq (x : Bool) : second P (sweep P x (sweep P false w)) = k 3 :=
      hw.2 [false,x,false]
    simp [transfer,eq]
  obtain ⟨k,hk,rfl⟩ := (suffix_member_iff P m).mpr ⟨_,ht⟩
  funext j
  change k (j+1) = false
  clear ht
  induction j generalizing k with
  | zero => exact aux hk
  | succ j ih => exact ih _ (spectrum_shift hk)


def invariant (P : Rules) (s : Bool) (w : List (Fin 3)) (x : Bool) : Bool :=
  (shear P (sweep P x w) ^^ parity (sweep P x w)) == (s && shear P w)

def childTest (P : Rules) : Bool :=
  [false,true].any fun s => [0,1,2].all fun i => [false,true].all (invariant P s (P i))

theorem child_case (P : Rules) (h : childTest P = true) {m : Mask} {n : Nat}
    (ht : TokenLength P m n) : shift m = zero := by
  obtain ⟨s,_,hs⟩ := List.any_eq_true.mp h
  let inv (u : List (Fin 3)) := ∀ x, (shear P (sweep P x u) ^^ parity (sweep P x u)) =
    (s && shear P u)
  have gen (i) : inv (P i) := by
    intro x
    exact beq_iff_eq.mp (List.all_eq_true.mp (every hs i) x (by cases x <;> simp))
  have app (u v) (hu : inv u) (hv : inv v) : inv (u ++ v) := by
    intro x
    rw [sweep_append,shear_append,parity_append,shear_append]
    exact (by decide : ∀ a b c d e f g : Bool, (a ^^ b) = (g && e) → (c ^^ d) = (g && f) →
      ((a ^^ c) ^^ (b ^^ d)) = (g && (e ^^ f))) _ _ _ _ _ _ _ (hu _) (hv _)
  have all (w : List (Fin 3)) : inv (w.flatMap P) := by
    induction w with
    | nil => intro x; cases s <;> rfl
    | cons i w ih => exact app _ _ (gen i) ih
  have aux {k} (hs' : spectrum P k) : k 2 = false := by
    obtain ⟨w,hw⟩ := hs'
    have hu : inv (sweep P false w) := by rw [sweep_stripe]; exact all _
    have he := hu false
    rw [shear_translates (realizes_step (realizes_step hw false) false).2,
        shear_translates (realizes_step hw false).2] at he
    exact (hw.2 [false,false]).symm.trans (by simpa [run] using he)
  obtain ⟨k,hk,rfl⟩ := (suffix_member_iff P m).mpr ⟨_,ht⟩
  funext j
  change k (j+2) = false
  clear ht
  induction j generalizing k with
  | zero => exact aux hk
  | succ j ih => exact ih _ (spectrum_shift hk)

end ClockSpectra.Cost
