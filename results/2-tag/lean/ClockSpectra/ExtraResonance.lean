import ClockSpectra.ExtraSource

/-! A discrete replacement for integration over punctured cylinders.
For an identity with the least positive number of parent letters, one
child inherits all of them. The other child has grade zero. A nonzero
drift in grade would contradict the uniform physical bound. -/
namespace ClockSpectra.Extra
open Profile

variable {P : Rules} {q : Nat} {w : W}

def drift (P : Rules) (q : Nat) := mass q (P 1) - 1

theorem mass_app (q : Nat) (u v : W) : mass q (u++v) = mass q u + mass q v := by
  simp [mass,Nat.add_mul]; omega

theorem mass_halves (q : Nat) (w : W) :
    mass q (stripe false w) + mass q (stripe true w) = mass q w := by
  have he := congrArg (fun n => n*q) (Binary.count_stripe 0 w)
  simp only [Nat.add_mul] at he
  have hs := stripe_lengths w
  unfold mass
  omega

theorem Source.flat (h : Source P 0 1 q) (u : W) :
    mass q (u.flatMap P) = mass q u + (u.count 1 : Int)*drift P q ∧
    (u.flatMap P).count 1 = u.count 1 * (P 1).count 1 := by
  induction u with
  | nil => simp [mass]
  | cons i u ih =>
    rw [List.flatMap_cons,List.count_append,mass_app,mass_cons,ih.1,ih.2]
    rcases h.cover i with rfl|rfl|rfl
    · have ha : mass q (P 0) = 1-(q:Int) := by
        unfold mass; rw [h.two,h.len];omega
      simp [ha,show mass q [0] = 1-(q:Int) by simp [mass],List.count_eq_zero.mpr h.closed]
      omega
    · simp only [List.count_cons_self,Nat.add_mul,Nat.one_mul,Int.natCast_add,Int.natCast_one,
        Int.add_mul,Int.one_mul,show mass q [1] = 1 by simp [mass],drift]
      constructor <;> omega
    · simp [h.copy]; omega

theorem Source.steps (h : Source P 0 1 q) (hb : (P 1).count 1 = 1) (w : W) :
    mass q (sweep P false w) + mass q (sweep P true w) =
      mass q w + (w.count 1 : Int)*drift P q ∧
    (sweep P false w).count 1 + (sweep P true w).count 1 = w.count 1 := by
  rw [sweep_stripe,sweep_stripe,(h.flat _).1,(h.flat _).1,(h.flat _).2,(h.flat _).2,hb,
    Nat.mul_one,Nat.mul_one]
  refine ⟨?_,Binary.count_stripe _ _⟩
  have he := congrArg (fun n : Nat => (n:Int)*drift P q) (Binary.count_stripe 1 w)
  simp only [Int.natCast_add,Int.add_mul] at he
  have hh := mass_halves q w
  omega

theorem Source.resonance (h : Source P 0 1 q) (hb : (P 1).count 1 = 1)
    (ht : Realizes P w zero) (hw : 0 < w.count 1) : drift P q = 0 := by
  generalize he : w.count 1 = k at *
  induction k using Nat.strongRecOn generalizing w with
  | ind k ih =>
    by_cases hz : drift P q = 0
    · exact hz
    obtain ⟨K,hK⟩ := ht.1
    let d := (k:Int)*drift P q
    have nonzero : d ≠ 0 := Int.mul_ne_zero (by omega) hz
    have climb (n : Nat) : ∃ v : W, Realizes P v zero ∧ v.count 1 = k ∧
        (∀ xs, (run P v xs).length ≤ K) ∧ mass q v = mass q w + n*d := by
      induction n with
      | zero => exact ⟨w,ht,he,hK,by simp⟩
      | succ n ind =>
        obtain ⟨v,hv,hk,hu,hm⟩ := ind
        obtain ⟨ha,hc⟩ := h.steps hb v
        have hl : Realizes P (sweep P false v) zero := realizes_step hv false
        have hr : Realizes P (sweep P true v) zero := realizes_step hv true
        rw [hk] at ha hc
        change _ = mass q v + d at ha
        rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
        by_cases hx : (sweep P false v).count 1 = 0
        · have := h.lower hx hl
          exact ⟨_,hr,by omega,fun xs => hu (true::xs),by omega⟩
        by_cases hy : (sweep P true v).count 1 = 0
        · have := h.lower hy hr
          exact ⟨_,hl,by omega,fun xs => hu (false::xs),by omega⟩
        exact (hz (ih _ (show (sweep P false v).count 1 < k by omega) hl rfl (by omega))).elim
    let n := K + K*q + 1
    obtain ⟨v,_,_,hu,hm⟩ := climb n
    have hv : v.length ≤ K := hu []
    have h₀ : w.length ≤ K := hK []
    have hv' := Nat.mul_le_mul_right q (Nat.le_trans (List.count_le_length (a := 0)) hv)
    have hw' := Nat.mul_le_mul_right q (Nat.le_trans (List.count_le_length (a := 0)) h₀)
    unfold mass at hm
    have hn : (n:Int) = K + ((K*q : Nat):Int) + 1 := by simp [n]
    rcases (show d ≤ -1 ∨ 1 ≤ d by omega) with hd|hd
    · have := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ (n:Int) by omega)
      rw [Int.mul_neg,Int.mul_one] at this
      omega
    · have := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ (n:Int) by omega)
      rw [Int.mul_one] at this
      omega

end ClockSpectra.Extra

