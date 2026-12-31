import MSSC.ShiftBasis
import MSSC.ShiftCopy

/-! Duplicate an entire mask block, translating by the next
generator. Only the appended half of the table is written. -/
namespace MSSC.RAM.Flow.ShiftK

variable {n H W w a b : Nat} {m : Mem} {xs ys : List Nat}

private theorem tape_append (left : QuotaK.Tape m a xs) (right : QuotaK.Tape m (a+xs.length) ys) :
    QuotaK.Tape m a (xs ++ ys) := by
  induction xs generalizing a with
  | nil => simpa using right
  | cons x xs ih =>
    rw [List.length_cons,show a+(xs.length+1) = a+1+xs.length by omega] at right
    exact ⟨left.1,ih left.2 right⟩

def copyBlock := Cmd.loop 23 2 copyOne

def copyStable (j : Nat) := j ≠ 4 ∧ j ≠ 6 ∧ (j < 11 ∨ 23 < j)

theorem copyBlock_eval (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1)
    (two : m 10 = 2) (shift : m 5 = w) (src : m 21 = a) (dst : m 22 = b)
    (rem : m 23 = xs.length) (read : QuotaK.Tape m a xs)
    (hw : w < 2^n) (fit : ∀ v ∈ xs, v < 2^n) (bits : 2*n+7 ≤ W)
    (lo : 80 ≤ a) (sep : a+xs.length ≤ b) (far : Addr H W (b+xs.length)) :
    ∃ t, Eval H W copyBlock m t ((15*n+14)*xs.length+1) ∧
      QuotaK.Tape t b (xs.map (fun v => v ^^^ w)) ∧
      (∀ j, copyStable j → j < b ∨ b+xs.length ≤ j → t j = m j) := by
  have reg := far.down (j:=23) (by omega)
  induction xs generalizing m a b with
  | nil =>
    rw [List.length_nil,Nat.mul_zero]
    exact ⟨m,.done reg (by rw [rem]; simp),by trivial,fun _ _ _ => rfl⟩
  | cons v xs ih =>
    rw [List.length_cons] at rem sep far ⊢
    obtain ⟨s,step,next,out,len,head,keep⟩ :=
      copyOne_eval dim zero one two shift src dst rem read.1 hw (fit _ List.mem_cons_self)
        bits lo (by omega) (far.down (by omega)) (far.down (by omega))
    have old (j : Nat) (hj : copyStable j) (low : j < 80) :=
      keep j hj.1 hj.2.1 hj.2.2 (by omega)
    have tail : QuotaK.Tape s (a+1) xs :=
      QuotaK.tape_congr read.2 (fun j hj top => keep j (by omega) (by omega) (by omega) (by omega))
    have z := (old 2 (by unfold copyStable; omega) (by decide)).trans zero
    obtain ⟨t,run,tape,save⟩ :=
      ih ((old 0 (by unfold copyStable; omega) (by decide)).trans dim) z
        ((old 3 (by unfold copyStable; omega) (by decide)).trans one)
        ((old 10 (by unfold copyStable; omega) (by decide)).trans two)
        ((old 5 (by unfold copyStable; omega) (by decide)).trans shift) next out len tail
        (fun x hx => fit x (List.mem_cons_of_mem _ hx)) (by omega) (by omega)
        (far.down (by omega))
    refine ⟨t,?_,⟨(save b (by unfold copyStable; omega) (by omega)).trans head,tape⟩,?_⟩
    · rw [Nat.mul_succ,show (15*n+14)*xs.length + (15*n+14) + 1 =
          1+(15*n+12)+1+((15*n+14)*xs.length+1) by omega]
      exact .again reg (by rw [rem]; omega) step (reg.down (by decide)) (Int.le_of_eq z) run
    · intro j hj away
      exact (save j hj (by omega)).trans (keep j hj.1 hj.2.1 hj.2.2 (by omega))

theorem expand_eval (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1)
    (two : m 10 = 2) (shift : m 5 = w) (src : m 21 = b) (dst : m 22 = ↑(b+xs.length : Nat))
    (rem : m 23 = xs.length) (read : QuotaK.Tape m b xs)
    (hw : w < 2^n) (fit : ∀ v ∈ xs, v < 2^n) (bits : 2*n+7 ≤ W)
    (lo : 80 ≤ b) (far : Addr H W (b+2*xs.length)) :
    ∃ t, Eval H W copyBlock m t ((15*n+14)*xs.length+1) ∧
      QuotaK.Tape t b (expand xs w) ∧
      (∀ j, copyStable j → j < b+xs.length ∨ b+2*xs.length ≤ j → t j = m j) := by
  obtain ⟨t,run,tape,save⟩ := copyBlock_eval dim zero one two shift src dst rem read hw fit
    bits lo (Nat.le_refl _) (far.down (by omega))
  exact ⟨t,run,tape_append (QuotaK.tape_congr read
    (fun j hj top => save j (by unfold copyStable; omega) (.inl top))) tape,
    fun j hj away => save j hj (by omega)⟩

end MSSC.RAM.Flow.ShiftK
