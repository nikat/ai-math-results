import ClockSpectra.PruneTriple
import ClockSpectra.Interleaving

/-!
# Eliminating an unavailable letter

Each surviving symbol is renamed. A production calling the eliminated
symbol cannot belong to a bounded letter. Its replacement by a triple
self-copy keeps that letter unavailable without adding any assumptions
on the other productions.
-/

namespace ClockSpectra.Prune
variable {α β : Type} {P : Table α} {Q : Table β} {w : List α} {m : Mask}

def Compatible (P : Table α) (Q : Table β) (f : α → β) :=
  ∀ i, Bounded P [i] → (P i).map f = Q (f i)

theorem map_available {f : α → β} (h : Compatible P Q f) (hw : Bounded P w)
    (xs : List Bool) : (run P w xs).map f = run Q (w.map f) xs := by
  have section_eq (u : List α) (hu : Bounded P u) (x : Bool) :
      (sweep P x u).map f = sweep Q x (u.map f) := by
    induction u generalizing x with
    | nil => rfl
    | cons i u ih =>
      have hi := bounded_letters.mp hu
      have ht : Bounded P u := bounded_letters.mpr (fun j hj => hi j (by simp [hj]))
      cases x <;> simp [sweep,h i (hi i (by simp)),ih ht]
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    have hs : Bounded P (sweep P x w) := by
      obtain ⟨B,hb⟩ := hw
      exact ⟨B,fun ys => hb (x::ys)⟩
    rw [run,run,ih hs,section_eq _ hw]

theorem map_clock {f : α → β} (h : Compatible P Q f) (hw : Realizes P w m) :
    Realizes Q (w.map f) m := by
  have hb := hw.1
  obtain ⟨B,hB⟩ := hw.1
  refine ⟨⟨B,fun xs => ?_⟩,fun xs => ?_⟩
  · rw [← map_available h hb,List.length_map]
    exact hB xs
  · rw [parity,← map_available h hb,List.length_map]
    exact hw.2 xs

theorem map_length {f : α → β} (h : Compatible P Q f) {k : Nat} (hw : ProgramLength P m k) :
    ProgramLength Q m k := by
  obtain ⟨u,rfl,hu⟩ := hw
  exact ⟨u.map f,List.length_map f,map_clock h hu⟩

def keep (e : Fin 3) (j : Fin 2) : Fin 3 :=
  if e = 0 then (if j = 0 then 1 else 2)
  else if j = 0 then 0 else if e = 1 then 2 else 1

def rename (e i : Fin 3) : Fin 2 :=
  if i = keep e 0 then 0 else 1

theorem keep_rename : ∀ e i, i ≠ e → keep e (rename e i) = i := by decide
theorem rename_keep : ∀ e j, rename e (keep e j) = j := by decide

def delete (P : Rules) (e : Fin 3) : Table (Fin 2) := fun j =>
  if e ∈ P (keep e j) then [j,j,j] else (P (keep e j)).map (rename e)

theorem to_delete {P : Rules} {e : Fin 3} (h : ¬ Bounded P [e]) :
    Compatible P (delete P e) (rename e) := by
  intro i hi
  have hn : i ≠ e := fun he => h (he ▸ hi)
  have ho : e ∉ P i := fun he => h (bounded_closed hi he)
  simp [delete,keep_rename e i hn,ho]

theorem of_delete (P : Rules) (e : Fin 3) :
    Compatible (delete P e) P (keep e) := by
  intro i hi
  have ho : e ∉ P (keep e i) := by
    intro he
    have ht := diagonal_le hi
    simp [delete,he] at ht
  rw [delete,ite_eq_right ho,List.map_map]
  have ident (u : List (Fin 3)) (hn : e ∉ u) : u.map (keep e ∘ rename e) = u := by
    induction u with
    | nil => rfl
    | cons j u ih =>
      simp only [List.mem_cons,not_or] at hn
      simp [keep_rename _ _ (Ne.symm hn.1),ih hn.2]
  exact ident _ ho

theorem delete_length {P : Rules} {e : Fin 3} (h : ¬ Bounded P [e])
    (m : Mask) (k : Nat) : ProgramLength P m k ↔ ProgramLength (delete P e) m k :=
  ⟨map_length (to_delete h),map_length (of_delete P e)⟩

theorem delete_spectrum {P : Rules} {e : Fin 3} (h : ¬ Bounded P [e]) :
    spectrum P = spectrum (delete P e) := by
  funext m
  apply propext
  simp only [spectrum_iff_length,delete_length h]

theorem lift_class {P : Rules} {e : Fin 3} (h : ¬ Bounded P [e]) {c : Label}
    (hc : HasClass (delete P e) c) : HasClass P c := by
  intro m
  rw [delete_spectrum h]
  exact hc m


/-- One- and two-letter obstructions plus critical edges. -/
def reject (P : Rules) (i : Fin 3) : Bool :=
  decide (2 < entry P i i) || (letters 3).any fun j =>
    decide (i ≠ j ∧ (gap P i*gap P j < entry P i j*entry P j i ∨
      (2 ≤ entry P i i ∧ 2 ≤ entry P j j ∧ j ∈ P i)))

theorem reject_sound {P : Rules} {i : Fin 3} (h : reject P i = true) : ¬ Bounded P [i] := by
  intro hb
  simp only [reject,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  rcases h with hd | ⟨j,_,hn,hm|⟨ha,hb',hx⟩⟩
  · exact Nat.not_lt_of_le (diagonal_le hb) hd
  · exact Nat.not_lt_of_le (minor_two hn hb) hm
  · exact critical_edge hn ha hb' hx hb

def removeOne (P : Rules) : Option (Fin 3) := (letters 3).find? (reject P)

theorem removeOne_sound {P : Rules} {i : Fin 3} (h : removeOne P = some i) :
    ¬ Bounded P [i] := reject_sound (List.find?_some h)

theorem removeOne_none {P : Rules} (h : removeOne P = none) : Proper P := by
  have ht (i : Fin 3) := List.find?_eq_none.mp h i (mem_letters i)
  constructor
  · intro i
    exact Nat.le_of_not_gt (fun hi => ht i (Bool.or_eq_true_iff.mpr
      (.inl (decide_eq_true hi))))
  · intro i j hn
    exact Nat.le_of_not_gt (fun h' => ht i (Bool.or_eq_true_iff.mpr
      (.inr (List.any_eq_true.mpr ⟨j,mem_letters j,decide_eq_true ⟨hn,.inl h'⟩⟩))))

end ClockSpectra.Prune
