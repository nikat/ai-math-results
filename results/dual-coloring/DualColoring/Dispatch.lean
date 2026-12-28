import DualColoring.RAM
import DualColoring.CellBits

/-!
# A single program for all residual sizes

A straight-line program correct on a subset of inputs can be run on
the full bank at the same cost. Its output there is unspecified outside
the subset. Multiplication by the corresponding indicator discards
these values, allowing a fixed sequence of programs to handle all sizes.
-/

namespace DualColoring.RAM
open Lean.Grind Lean.Grind.Semiring

variable {Ω F : Type} {A : Mem Ω F} {x : Ω → F} {P : Ω → Prop}

def Mem.restrict (A : Mem Ω F) (P : Ω → Prop) : Mem {w // P w} F :=
  ⟨A.bank.map (fun f w => f w.val)⟩

theorem Mem.Has.restrict (h : A.Has x) (P : Ω → Prop) :
    (A.restrict P).Has (fun w => x w.val) := by
  rcases h with h | ⟨a,rfl⟩
  · exact .inl (List.mem_map.mpr ⟨x,h,rfl⟩)
  · exact Has.lit _ a

theorem Mem.Has.unrestrict {y : {w // P w} → F} (h : (A.restrict P).Has y) :
    ∃ x, A.Has x ∧ (fun w : {w // P w} => x w.val) = y := by
  rcases h with h | ⟨a,rfl⟩
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨x,.inl hx,rfl⟩
  · exact ⟨_,Has.lit A a,rfl⟩

variable [CommSemiring F] {c d n : Nat}

/-- For each instruction, keep literal operands and lift register
operands from the corresponding full bank. The length and bank order are preserved. -/
theorem Steps.unrestrict {U V : Mem {w // P w} F} (h : Steps U c V)
    (ha : A.restrict P = U) : ∃ B, Steps A c B ∧ B.restrict P = V := by
  induction h generalizing A with
  | nil => exact ⟨A,.nil _,ha⟩
  | op hx hy b =>
    subst_vars
    obtain ⟨x,hx',rfl⟩ := hx.unrestrict
    obtain ⟨y,hy',rfl⟩ := hy.unrestrict
    exact ⟨_,.op hx' hy' b,rfl⟩
  | cat _ _ ih ik =>
    obtain ⟨B,hb,eb⟩ := ih ha
    obtain ⟨C,hc,ec⟩ := ik eb
    exact ⟨C,hb.cat hc,ec⟩

/-- A total output with the prescribed values on the restricted domain. -/
theorem Build.unrestrict {y : {w // P w} → F}
    (h : Build (A.restrict P) c (fun B => B.Has y)) :
    ∃ x, Build A c (fun B => B.Has x) ∧ ∀ w : {w // P w}, x w.val = y w := by
  obtain ⟨V,k,hk,hv,hy⟩ := h
  obtain ⟨B,hb,rfl⟩ := hv.unrestrict (A := A) rfl
  obtain ⟨x,hx,rfl⟩ := hy.unrestrict
  exact ⟨x,⟨B,k,hk,hb,hx⟩,fun _ => rfl⟩

private theorem gated (size : Ω → Nat) (x : Ω → F) (i : Nat)
    (gate : Build A d (fun B => B.Has (fun w => bit (decide (size w = i)))))
    (job : Build (A.restrict (fun w => size w = i)) c (fun B => B.Has (fun w => x w.val))) :
    Build A (c+d+1) (fun B => B.Has (fun w => if size w = i then x w else 0)) := by
  obtain ⟨y,h,eq⟩ := job.unrestrict
  rw [Nat.add_assoc]
  refine h.bind fun _ e hy => ?_
  refine (gate.lift e (fun g hr => hr.mono g)).bind fun _ e' hg => ?_
  refine (Build.mul hg (hy.mono e')).map fun _ _ hz => ?_
  have prod (w : Ω) :
      bit (decide (size w = i)) * y w = if size w = i then x w else 0 := by
    by_cases he : size w = i
    · have hx : y w = x w := eq ⟨w,he⟩
      simp [bit, he, hx, one_mul]
    · simp [bit, he, zero_mul]
  simpa only [prod] using hz

private theorem sum_succ (a i : Nat) (z : F) :
    (if a < i+1 then z else 0) =
      (if a < i then z else 0) + (if a = i then z else 0) := by
  by_cases e : a = i
  · subst a
    simp [add_comm (0 : F), add_zero]
  · have he : a < i+1 ↔ a < i := by omega
    simp [he, e, add_zero]

/-- Run all n+1 size-specific jobs with fixed addresses. Each size
incurs its job, its indicator, one multiplication and one addition. -/
theorem dispatch (size : Ω → Nat) (bound : ∀ w, size w ≤ n) (x : Ω → F)
    (gate : ∀ i, i ≤ n → Build A d (fun B => B.Has (fun w => bit (decide (size w = i)))))
    (job : ∀ i, i ≤ n → Build (A.restrict (fun w => size w = i)) c
      (fun B => B.Has (fun w => x w.val))) :
    Build A ((n+1)*(c+d+2)) (fun B => B.Has x) := by
  suffices scan : ∀ i ≤ n+1, Build A (i * (c+d+2))
      (fun B => B.Has (fun w => if size w < i then x w else 0)) by
    have lt (w : Ω) : size w < n+1 := Nat.lt_succ_of_le (bound w)
    simpa only [lt, ↓reduceIte] using scan (n+1) (Nat.le_refl _)
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Nat.zero_mul, Nat.not_lt_zero, ↓reduceIte]
    exact Build.pure (Has.lit A 0)
  | succ i ih =>
    intro hi
    have h := Nat.le_of_succ_le_succ hi
    have term := gated size x i (gate i h) (job i h)
    rw [Nat.succ_mul]
    simp only [sum_succ]
    refine (ih (Nat.le_of_lt hi)).bind fun _ e sum => ?_
    refine Build.bind (d := 1) (term.lift e (fun g hr => hr.mono g)) fun _ e' addend => ?_
    exact Build.add (sum.mono e') addend

end DualColoring.RAM
