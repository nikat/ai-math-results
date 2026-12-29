import ClockSpectra.TraceFourStage

/-!
# Descent through a concentrated stripe

The new X is the active section of the old X. The old X itself
becomes the new Y. This change uses physical words only and makes
the transfer of an odd identity a one-step operation.
-/
namespace ClockSpectra.Trace.Four.Stage
variable {P : Rules} (s : Stage P) (z : Bool)

def blocks : Rules := fun i => if i = 0 then s.u 1 else
  if i = 1 then (s.r 1 z).flatMap s.u else [2]

def lower (w : Word) := w.map (fun i => if i = 1 then 0 else 2 : Token → Token)

theorem lower_counts (w : Word) : (lower w).count 1 = 0 ∧ (lower w).count 0 = w.count 1 := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons i w ih =>
    unfold lower at *
    by_cases hi : i = 1 <;> simp [hi,ih]

theorem lower_flat {w : Word} (hw : w.count 0 = 0) :
    (lower w).flatMap (s.blocks z) = w.flatMap s.u := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.count_cons] at hw
    have he := ih (by omega)
    unfold lower at *
    rcases (by decide : ∀ i : Token, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
    · simp at hw
    · rw [List.map_cons,List.flatMap_cons,he,List.flatMap_cons]; rfl
    · rw [List.map_cons,List.flatMap_cons,he,List.flatMap_cons,s.copy]; rfl

def rew (i : Token) (x : Bool) : Word :=
  if i = 1 ∧ x = z then [1] else lower (s.r i x)

def rows : Rows := fun i x =>
  if i = 1 then lower (s.sub x (s.r 1 z)) else
    if i = 0 then s.rew z 1 x else s.rew z 2 x

variable {s z} (hs : s.q z = 4)
include hs

theorem passive {i : Token} {x : Bool} (h : ¬(i = 1 ∧ x = z)) : (s.r i x).count 0 = 0 := by
  by_cases hi : i = 1
  · subst i
    have ho := s.q_sum
    change s.q x = 0
    cases x <;> cases z <;> simp at * <;> omega
  · exact s.noY hi x

theorem rewrite_flat (i : Token) (x : Bool) :
    (s.rew z i x).flatMap (s.blocks z) = (s.r i x).flatMap s.u := by
  unfold rew
  split
  next h =>
    obtain ⟨rfl,rfl⟩ := h
    rw [List.flatMap_cons,List.flatMap_nil,List.append_nil]; rfl
  next h => exact s.lower_flat z (passive hs h)

theorem rewrite_counts (i : Token) (x : Bool) :
    (s.rew z i x).count 1 = (if i = 1 ∧ x = z then 1 else 0) ∧
      (s.rew z i x).count 0 = (s.r i x).count 1 := by
  unfold rew
  split
  next h =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,(s.noX (by decide) _).symm⟩
  next => exact lower_counts _

theorem next_size (i : Token) (x : Bool) :
    2*weight (s.blocks z) (s.rows z i x) + x.toNat =
      (s.blocks z i).length + (x ^^ ClockSpectra.parity (s.blocks z i)).toNat +
      2*(4*s.b)*(s.rows z i x).count 1 + 2*s.a*(s.rows z i x).count 0 := by
  by_cases hi : i = 1
  · subst i
    have hc := s.zeroY (s.noX (i := 1) (by decide) z) x
    have he := s.sizes (s.r 1 z) x
    rw [hc,Nat.mul_zero,Nat.add_zero] at he
    change 2*weight (s.blocks z) (lower _) + _ = weight s.u (s.r 1 z) + _ +
      2*(4*s.b)*(lower _).count 1 + 2*s.a*(lower _).count 0
    rw [(lower_counts _).1,(lower_counts _).2,Nat.mul_zero,Nat.add_zero]
    unfold weight at *
    rw [s.lower_flat z hc]
    exact he
  · have aux (j : Token) (h : s.blocks z i = s.u j) (hr : s.rows z i x = s.rew z j x) :
        2*weight (s.blocks z) (s.rows z i x) + x.toNat =
          (s.blocks z i).length + (x ^^ ClockSpectra.parity (s.blocks z i)).toNat +
          2*(4*s.b)*(s.rows z i x).count 1 + 2*s.a*(s.rows z i x).count 0 := by
      rw [h,hr,weight,rewrite_flat hs,(rewrite_counts hs _ _).1,(rewrite_counts hs _ _).2]
      have he := s.size j x
      unfold weight at he
      split
      next h =>
        obtain ⟨rfl,rfl⟩ := h
        unfold q at hs
        rw [hs] at he
        omega
      next h =>
        rw [passive hs h] at he
        omega
    rcases (by decide : ∀ i : Token, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
    · exact aux 1 rfl rfl
    · contradiction
    · exact aux 2 s.copy.symm rfl

def descend : Stage P where
  u := s.blocks z
  r := s.rows z
  a := 4*s.b
  b := s.a
  pos := by have := s.pos; omega
  copy := rfl
  section_eq := by
    intro i x
    rcases (by decide : ∀ i : Token, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
    · exact (s.section_eq 1 x).trans (rewrite_flat hs 1 x).symm
    · exact (s.sub_flat (s.r 1 z) x).trans
        (s.lower_flat z (s.zeroY (s.noX (i := 1) (by decide) z) x)).symm
    · change sweep P x [2] = (s.rew z 2 x).flatMap (s.blocks z)
      rw [rewrite_flat hs,←s.section_eq,s.copy]
  countX := by
    intro i
    rcases (by decide : ∀ i : Token, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
    · change (s.rew z 1 false).count 1 + (s.rew z 1 true).count 1 = 1
      rw [(rewrite_counts hs _ _).1,(rewrite_counts hs _ _).1]
      cases z <;> decide
    · change (lower (s.sub false _)).count 1 + (lower (s.sub true _)).count 1 = 0
      rw [(lower_counts _).1,(lower_counts _).1]
    · change (s.rew z 2 false).count 1 + (s.rew z 2 true).count 1 = 0
      rw [(rewrite_counts hs _ _).1,(rewrite_counts hs _ _).1]
      simp
  countY := by
    intro i
    rcases (by decide : ∀ i : Token, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
    · change (s.rew z 1 false).count 0 + (s.rew z 1 true).count 0 = 0
      rw [(rewrite_counts hs _ _).2,(rewrite_counts hs _ _).2]
      exact s.countX 1
    · change (lower (s.sub false _)).count 0 + (lower (s.sub true _)).count 0 = 4
      rw [(lower_counts _).2,(lower_counts _).2]
      exact (s.visit_sum z).trans hs
    · change (s.rew z 2 false).count 0 + (s.rew z 2 true).count 0 = 0
      rw [(rewrite_counts hs _ _).2,(rewrite_counts hs _ _).2]
      exact s.countX 2
  size := next_size hs

theorem descend_q (x : Bool) : (descend hs).q x = s.visit z x :=
  (lower_counts (s.sub x (s.r 1 z))).2

omit hs in
def convert (s : Stage P) (z : Bool) (x : Bool) : Word → Word
  | [] => []
  | i::w => s.rew z i x ++ s.convert z (x ^^ ClockSpectra.parity (s.u i)) w

theorem convert_flat (w : Word) (x : Bool) :
    (s.convert z x w).flatMap (descend hs).u = sweep P x (w.flatMap s.u) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [convert,List.flatMap_append,ih,List.flatMap_cons,sweep_append,s.section_eq]
    exact congrArg (· ++ _) (rewrite_flat hs i x)

theorem convert_counts (w : Word) :
    (s.convert z false w).count 1 + (s.convert z true w).count 1 = w.count 1 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [convert,convert,List.count_append,List.count_append,(rewrite_counts hs _ _).1,
      (rewrite_counts hs _ _).1,List.count_cons]
    cases z <;> cases ClockSpectra.parity (s.u i) <;> by_cases hi : i = 1 <;>
      simp [hi] at * <;> omega

theorem descend_odd (h : s.Odd) : (descend hs).Odd := by
  obtain ⟨w,hw,ho⟩ := h
  have he := convert_counts hs w
  obtain ⟨x,hx⟩ : ∃ x, (s.convert z x w).count 1 % 2 = 1 := by
    rw [Bool.exists_bool]
    omega
  refine ⟨_,?_,hx⟩
  unfold Good
  rw [convert_flat hs]
  exact realizes_step hw x

end ClockSpectra.Trace.Four.Stage

