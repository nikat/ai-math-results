import ClockSpectra.ExtraGrade

/-! Integer weights for the lower subsystem. The weight of each physical
letter equals the grade of its production: the two sections are the
identity and that production. -/
namespace ClockSpectra.Extra
open Profile Same ClockSpectra.Singleton
abbrev W := List Letter

structure Source (P : Rules) (i j : Letter) (q : Nat) : Prop where
  cover : ∀ x, x = i ∨ x = j ∨ x = 2
  ne : i ≠ j
  nc : (2 : Letter) ≠ j
  copy : P 2 = [2]
  closed : j ∉ P i
  two : (P i).count i = 2
  len : (P i).length = q+1
  large : 1 < q

variable {P : Rules} {i j : Letter} {q : Nat} {u w : W}

def clone (P : Rules) (j : Letter) : Rules := fun a => if a = j then [2] else P a

theorem Source.base (h : Source P i j q) : Base (clone P j) i j 2 1 :=
  ⟨h.cover,by decide,by simp [clone,Opposite.shifts,h.nc,h.copy],by simp [clone,h.nc,h.copy]⟩

theorem Source.same (h : Source P i j q) (hw : j ∉ w) (xs) :
    run (clone P j) w xs = run P w xs := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    have eq (v : W) (hv : j ∉ v) : v.flatMap (clone P j) = v.flatMap P ∧ j ∉ v.flatMap P := by
      induction v with
      | nil => simp
      | cons a v ih =>
        simp only [List.mem_cons,not_or] at hv
        have hs : j ∉ P a := by
          rcases h.cover a with rfl|rfl|rfl
          · exact h.closed
          · exact (hv.1 rfl).elim
          · simp [h.copy,Ne.symm h.nc]
        have ha : clone P j a = P a := by simp [clone,Ne.symm hv.1]
        exact ⟨by rw [List.flatMap_cons,List.flatMap_cons,ha,(ih hv.2).1],
          by simp [hs,(ih hv.2).2]⟩
    obtain ⟨hh,hn⟩ := eq (stripe x w) (fun hx => hw (Terminal.stripe_sub _ _ _ hx))
    rw [run,run,sweep_stripe,sweep_stripe,hh]
    exact ih hn

theorem Source.action (h : Source P i j q) (hw : j ∉ w) :
    op P true w = op (clone P j) true w := by
  funext p n
  simp only [op,norm,ClockSpectra.action,h.same hw]

theorem Source.gradeC (h : Source P i j q) : Grade (op P true [2]) 1 := by
  rw [h.action (by simp [Ne.symm h.nc])]
  have he : clone P j 2 = [2] := h.base.copy
  have ht := h.base.TC
  rw [he] at ht
  rw [ht]
  exact .unit _

theorem Source.gradeA (h : Source P i j q) (hb : Bounded P [i]) :
    Grade (op P true [i]) (1-(q:Int)) := by
  have hq : clone P j i = P i := by simp [clone,h.ne]
  have hh : Bounded (clone P j) (clone P j i) := by
    obtain ⟨K,hK⟩ := hb
    refine ⟨K,fun xs => ?_⟩
    rw [hq,h.same h.closed]
    simpa [run,sweep] using hK (false::xs)
  have hg : Grade (op P true (P i)) (1-(q:Int)) := by
    have ht := grade h.base (by rw [hq,h.two]) (by rw [hq,h.len]; exact Nat.succ_lt_succ h.large) hh
    rw [hq] at ht
    rw [h.action h.closed]
    exact ht.reindex (by rw [h.len];omega)
  have hs : Sections (op P true [i]) true (T 0) (op P true (P i)) := by
    intro x p
    rw [op_step,T_zero]
    cases x <;> simp [pick,sweep]
  exact (Grade.node hs (.unit _) hg).reindex (by omega)

theorem grade_word (m : W → Int) (hn : m [] = 0)
    (hc : ∀ i v, m (i::v) = m [i]+m v)
    (hd : ∀ a ∈ w, Grade (op P true [a]) (m [a])) :
    Grade (op P true w) (m w) := by
  induction w with
  | nil => rw [hn,op_nil,← T_zero]; exact .unit _
  | cons a w ih =>
    rw [hc,show a::w = [a] ++ w from rfl,op_append]
    exact (hd _ (by simp)).comp (ih (fun i hi => hd _ (by simp [hi])))

def mass (q : Nat) (w : W) : Int := w.length - ((w.count 0 * q : Nat) : Int)

theorem mass_cons (q : Nat) (i : Letter) (w : W) :
    mass q (i::w) = mass q [i] + mass q w := by
  simp [mass,List.count_cons,Nat.add_mul]; omega

theorem Source.lower (h : Source P 0 1 q) (hw : w.count 1 = 0) (ht : Realizes P w zero) :
    mass q w = 0 := by
  have hg : Grade (op P true w) (mass q w) := by
    apply grade_word _ (by simp [mass]) (mass_cons _)
    intro i hi
    have ne : i ≠ 1 := fun he => List.count_eq_zero.mp hw (he ▸ hi)
    rcases h.cover i with rfl|rfl|rfl
    · exact (h.gradeA (bounded_letters.mp ht.1 _ hi)).reindex (by simp [mass])
    · contradiction
    · exact h.gradeC.reindex (by simp [mass])
  exact (hg.translation (token_op ht)).1

end ClockSpectra.Extra

