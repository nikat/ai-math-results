import ClockSpectra.Binary
import ClockSpectra.PruneEven
import ClockSpectra.Reorder
import ClockSpectra.SmallCaps

/-! Dropping a production with identity action preserves all parities and
does not increase the length reached on any history. -/
namespace ClockSpectra.NonErase
open Profile
variable {α : Type} [DecidableEq α] {P : Table α} {e : α} {u v : List α}

def project (P : Table α) (e : α) : Table α := fun i => if i = e then [] else P i

inductive Sim (P : Table α) : List α → List α → Prop
  | nil : Sim P [] []
  | keep (i : α) {u v} (h : Sim P u v) : Sim P (i :: u) (i :: v)
  | skip {q u v} (hq : Translates P q zero) (h : Sim P u v) : Sim P (q ++ u) v

omit [DecidableEq α] in
theorem Sim.same (w : List α) : Sim P w w := by
  induction w with
  | nil => exact .nil
  | cons i w ih => exact .keep i ih

omit [DecidableEq α] in
theorem Sim.append {s t : List α} (h : Sim P u v) (g : Sim P s t) :
    Sim P (u ++ s) (v ++ t) := by
  induction h with
  | nil => exact g
  | keep i _ ih => exact .keep i ih
  | skip hq _ ih => rw [List.append_assoc]; exact .skip hq ih

omit [DecidableEq α] in
theorem Sim.stats (h : Sim P u v) : parity u = parity v ∧ v.length ≤ u.length := by
  induction h with
  | nil => exact ⟨rfl,Nat.le_refl 0⟩
  | keep i _ ih => exact ⟨by simp [ih.1],Nat.succ_le_succ ih.2⟩
  | @skip q u v hq _ ih =>
    have eq : parity q = false := hq []
    exact ⟨by simp [parity_append,eq,ih.1],by rw [List.length_append]; omega⟩

theorem Sim.child (he : Translates P (P e) zero) (h : Sim P u v) (x : Bool) :
    Sim P (sweep P x u) (sweep (project P e) x v) := by
  induction h generalizing x with
  | nil => exact .nil
  | keep i _ ih =>
    cases x with
    | true => exact ih false
    | false =>
      change Sim P (P i ++ _) (project P e i ++ _)
      unfold project
      by_cases h : i = e
      · rw [h,ite_eq_left rfl,List.nil_append]
        exact .skip he (ih true)
      · rw [ite_eq_right h]; exact (Sim.same _).append (ih true)
  | @skip q u v hq _ ih =>
    have eq : parity q = false := hq []
    rw [sweep_append,eq,Bool.xor_false]
    exact .skip (fun xs => hq (x::xs)) (ih x)

theorem Sim.path (he : Translates P (P e) zero) (h : Sim P u v) (xs) :
    Sim P (run P u xs) (run (project P e) v xs) := by
  induction xs generalizing u v with
  | nil => exact h
  | cons x xs ih => exact ih (h.child he x)

theorem realizes_project {m : Mask} (he : Translates P (P e) zero)
    (h : Realizes P u m) : Realizes (project P e) u m := by
  obtain ⟨⟨B,hb⟩,ht⟩ := h
  have hh (xs) := (Sim.path he (Sim.same u) xs).stats
  exact ⟨⟨B,fun xs => Nat.le_trans (hh xs).2 (hb xs)⟩,
    fun xs => (hh xs).1.symm.trans (ht xs)⟩

theorem unproject {m : Mask} (he : Translates P (P e) zero)
    (hb : Bounded P u) (h : Realizes (project P e) u m) : Realizes P u m :=
  ⟨hb,fun xs => (Sim.path he (Sim.same u) xs).stats.1.trans (h.2 xs)⟩

theorem project_spectrum (he : Translates P (P e) zero) (hb : ∀ u, Bounded P u) :
    spectrum P = spectrum (project P e) := by
  funext m
  apply propext
  exact ⟨fun ⟨w,hw⟩ => ⟨w,realizes_project he hw⟩,fun ⟨w,hw⟩ => ⟨w,unproject he (hb w) hw⟩⟩

omit [DecidableEq α] in
theorem cap_bounded (hc : ∀ i, (P i).length ≤ 2) (u : List α) : Bounded P u := by
  apply bounded_letters.mpr
  intro i _
  have aux (v : List α) (h : v.length ≤ 2) (xs) : (run P v xs).length ≤ 2 := by
    induction xs generalizing v with
    | nil => exact h
    | cons x xs ih =>
      rw [run]
      apply ih
      rw [sweep_stripe]
      have hs : (stripe x v).length ≤ 1 := by
        obtain ⟨h₀,h₁⟩ := stripe_lengths v
        cases x <;> omega
      cases he : stripe x v with
      | nil => exact Nat.zero_le _
      | cons a w =>
        rw [he,List.length_cons] at hs
        rw [show w = [] from List.length_eq_zero_iff.mp (by omega)]
        simpa using hc a
  exact ⟨2,aux _ (by simp)⟩

theorem project_settled {P : Rules} {e : Fin 3} {c : Label} {d : Nat}
    (he : Translates P (P e) zero) (hb : ∀ u, Bounded P u)
    (hs : Settled (project P e) c d) : Settled P c d := by
  refine ⟨fun m => by rw [project_spectrum he hb]; exact hs.1 m,fun m hm => ?_⟩
  obtain ⟨k,hk,u,hu,hw⟩ := hs.2 m hm
  exact ⟨k,hk,u,hu,unproject he (hb u) hw⟩

end ClockSpectra.NonErase
