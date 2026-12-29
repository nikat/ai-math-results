import HeapBounds.PosteriorFocus

/-! Compare two maxima inside a larger forest. Both successor
forests account for all earlier relations, including ancestors. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false


theorem Ctx.nodup (c : Ctx) (t : Forest) (h : (c.plug t).keys.Nodup) : t.keys.Nodup := by
  induction c generalizing t with
  | hole => exact h
  | above c x ih => exact (List.nodup_cons.mp (ih (.top x t) h)).2
  | fst c b ih => exact (List.nodup_append.mp (ih (.pair t b) h)).1
  | snd c a ih => exact (List.nodup_append.mp (ih (.pair a t) h)).2.1

namespace Forest

def race (x y : ℕ) (a b : Forest) := pair (.top x a) (.top y b)
def win (x y : ℕ) (a b : Forest) := top x (pair a (.top y b))

theorem win_perm (x y : ℕ) (a b : Forest) : (win x y a b).keys.Perm (race x y a b).keys :=
  List.Perm.refl _

theorem win_eq (x y : ℕ) (a b : Forest) (v : Val) :
    (win x y a b).holds v ↔ (race x y a b).holds v ∧ v x > v y := by
  simp only [win,race,holds,Higher,keys,List.mem_append,List.mem_cons]
  constructor
  · rintro ⟨h,t,u,s⟩
    exact ⟨⟨⟨fun i hi => h i (.inl hi),t⟩,u,s⟩,h y (.inr (.inl rfl))⟩
  · rintro ⟨⟨⟨p,t⟩,u,s⟩,q⟩
    refine ⟨?_,t,u,s⟩
    rintro i (hi|rfl|hi)
    · exact p i hi
    · exact q
    · exact lt_trans (u i hi) q

theorem win_scale (x y : ℕ) (a b : Forest) :
    (a.size+1+(b.size+1))*(win x y a b).count =
      (a.size+1)*(race x y a b).count := by
  simp only [win,race,count,size_top]
  rw [show a.size+1+(b.size+1) = a.size+(b.size+1)+1 by omega]
  have m := Nat.add_one_mul_choose_eq (a.size+(b.size+1)) a.size
  rw [mul_left_comm, m]
  ring

theorem win_mass {n : ℕ} (c : Ctx) (x y : ℕ) (a b : Forest)
    (lab : (c.plug (race x y a b)).keys.Perm (List.range n)) :
    (a.size+1+(b.size+1))*(ranks n (c.plug (win x y a b))).card =
      (a.size+1)*(ranks n (c.plug (race x y a b))).card := by
  have p := c.perm (win_perm x y a b)
  rw [card (p.trans lab),card lab]
  exact c.scale (win_perm x y a b).length_eq (win_scale x y a b)

theorem wins {n : ℕ} (c : Ctx) (x y : ℕ) (a b : Forest) :
    ranks n (c.plug (win x y a b)) =
    (ranks n (c.plug (race x y a b))).filter fun σ => value σ x > value σ y := by
  ext σ
  rw [mem_filter,mem,mem]
  exact c.extend (win_perm x y a b) (win_eq x y a b (value σ))

theorem loses {n : ℕ} (c : Ctx) (x y : ℕ) (a b : Forest)
    (lab : (c.plug (race x y a b)).keys.Perm (List.range n)) :
    ranks n (c.plug (win y x b a)) =
    (ranks n (c.plug (race x y a b))).filter fun σ => ¬value σ x > value σ y := by
  have p : Same (c.plug (race y x b a)) (c.plug (race x y a b)) := (comm _ _).lift c
  have nd := (lab.symm.nodup List.nodup_range)
  have hx := c.subset (race x y a b) (show x ∈ (race x y a b).keys by simp [race,keys])
  have hy := c.subset (race x y a b) (show y ∈ (race x y a b).keys by simp [race,keys])
  have ne : x ≠ y := by
    intro he
    have e : (race x y a b).keys.Nodup := by
      exact Ctx.nodup c _ nd
    have nn := (List.nodup_cons.mp e).1
    exact nn (List.mem_append_right _ (he.symm ▸ List.mem_cons_self))
  rw [wins]
  apply Finset.ext
  intro σ
  rw [mem_filter,mem_filter,mem,mem,p.iff]
  have hx' := List.mem_range.mp (lab.mem_iff.mp hx)
  have hy' := List.mem_range.mp (lab.mem_iff.mp hy)
  have e : value σ x ≠ value σ y := by
    intro he
    simp only [value,dite_eq_left hx',dite_eq_left hy'] at he
    exact ne (congrArg Fin.val (σ.injective (Fin.ext he)))
  exact and_congr Iff.rfl (by omega)

end Forest

end
end HeapBounds.Upper
