import HeapBounds.PosteriorForest

/-! A context keeps ancestor and sibling constraints while ranks
are conditioned in a smaller group. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false


inductive Ctx where
  | hole
  | above (c : Ctx) (x : ℕ)
  | fst (c : Ctx) (b : Forest)
  | snd (c : Ctx) (a : Forest)

namespace Ctx
def plug : Ctx → Forest → Forest
  | .hole,t => t
  | .above c x,t => c.plug (.top x t)
  | .fst c u,t => c.plug (.pair t u)
  | .snd c u,t => c.plug (.pair u t)

variable {t u : Forest}

theorem perm (c : Ctx) (h : t.keys.Perm u.keys) :
    (c.plug t).keys.Perm (c.plug u).keys := by
  induction c generalizing t u with
  | hole => exact h
  | above c x ih => exact ih (t := .top x t) (u := .top x u) (h.cons x)
  | fst c b ih => exact ih (t := .pair t b) (u := .pair u b) (h.append_right _)
  | snd c a ih => exact ih (t := .pair a t) (u := .pair a u) (h.append_left _)

theorem subset (c : Ctx) (t : Forest) : t.keys ⊆ (c.plug t).keys := by
  induction c generalizing t with
  | hole => exact List.Subset.refl _
  | above c x ih => exact fun _ h => ih (.top x t) (List.mem_cons_of_mem _ h)
  | fst c b ih => exact (List.subset_append_left _ _).trans (ih (.pair t b))
  | snd c a ih => exact (List.subset_append_right _ _).trans (ih (.pair a t))

theorem inside (c : Ctx) {v : Val} (h : (c.plug t).holds v) : t.holds v := by
  induction c generalizing t with
  | hole => exact h
  | above c x ih => exact (ih (t := .top x t) h).2
  | fst c b ih => exact (ih (t := .pair t b) h).1
  | snd c a ih => exact (ih (t := .pair a t) h).2

theorem scale (c : Ctx) {m n : ℕ} (k : t.size = u.size)
    (h : m*t.count = n*u.count) : m*(c.plug t).count = n*(c.plug u).count := by
  induction c generalizing t u with
  | hole => exact h
  | above c x ih =>
    exact ih (t := .top x t) (u := .top x u) (by simp [k]) h
  | fst c b ih =>
    apply ih (t := .pair t b) (u := .pair u b) (by simp [k])
    simp only [Forest.count,k,← mul_assoc,h]
  | snd c a ih =>
    apply ih (t := .pair a t) (u := .pair a u) (by simp [k])
    simp only [Forest.count,k,← mul_assoc]
    rw [mul_right_comm m,mul_right_comm n,h]

theorem extend (c : Ctx) {v : Val} {Q : Prop} (p : t.keys.Perm u.keys)
    (h : t.holds v ↔ u.holds v ∧ Q) :
    (c.plug t).holds v ↔ (c.plug u).holds v ∧ Q := by
  induction c generalizing t u with
  | hole => exact h
  | above c x ih =>
    apply ih (t := .top x t) (u := .top x u) (p.cons _)
    have e : Higher v x t.keys ↔ Higher v x u.keys := by simp [Higher,p.mem_iff]
    simp only [Forest.holds,e,h,and_assoc]
  | fst c b ih =>
    apply ih (t := .pair t b) (u := .pair u b) (p.append_right _)
    simp only [Forest.holds,h]
    tauto
  | snd c a ih =>
    apply ih (t := .pair a t) (u := .pair a u) (p.append_left _)
    simp only [Forest.holds,h,and_assoc]

end Ctx

namespace Forest
structure Same (t u : Forest) : Prop where
  perm : t.keys.Perm u.keys
  iff : ∀ v, t.holds v ↔ u.holds v

theorem Same.refl (t : Forest) : Same t t := ⟨.rfl,fun _ => Iff.rfl⟩
theorem Same.symm {t u : Forest} (e : Same t u) : Same u t :=
  ⟨e.perm.symm,fun _ => (e.iff _).symm⟩

theorem Same.trans {s t u : Forest} (e : Same s t) (f : Same t u) : Same s u :=
  ⟨e.perm.trans f.perm,fun _ => (e.iff _).trans (f.iff _)⟩

theorem Same.lift {t u : Forest} (e : Same t u) (c : Ctx) :
    Same (c.plug t) (c.plug u) := by
  refine ⟨c.perm e.perm,fun v => ?_⟩
  simpa using c.extend (Q := True) (v := v) e.perm (by simp [e.iff])

theorem comm (t u : Forest) : Same (.pair t u) (.pair u t) :=
  ⟨List.perm_append_comm,fun _ => and_comm⟩
theorem assoc (s t u : Forest) : Same (.pair (.pair s t) u) (.pair s (.pair t u)) :=
  ⟨by simp [keys],fun _ => and_assoc⟩
theorem left_empty (s : Forest) : Same (.pair .empty s) s :=
  ⟨.rfl,fun _ => by simp [holds]⟩

end Forest

end
end HeapBounds.Upper
