import ClockSpectra.SingletonParse

/-!
# Executable classifier for a nonclosed source above two positive shifts

For equal parity shifts, two independent copying singletons can be
identified. For a rule B → C^k and C → C, the weighted parser yields
the slope or central-gap test and a scalar gcd, without computing any
periodic-displacement lattice.
-/
namespace ClockSpectra.Singleton
open Opposite

def eligible (P : Table (Fin 3)) (X B C : Fin 3) : Prop :=
  (P X).count X = 2 ∧ 2 < (P X).length ∧ P C = [C] ∧ 0 < (P B).length ∧
    (P B = List.replicate (P B).length C ∨ P B = [B])

instance (P : Table (Fin 3)) (X B C : Fin 3) : Decidable (eligible P X B C) := by
  unfold eligible;infer_instance

private theorem distinct {X B C : Fin 3} (hc : ∀ i, i = X ∨ i = B ∨ i = C) :
    X ≠ B ∧ X ≠ C ∧ B ≠ C :=
  (by decide : ∀ X B C : Fin 3, (∀ i, i = X ∨ i = B ∨ i = C) →
    X ≠ B ∧ X ≠ C ∧ B ≠ C) X B C hc

private theorem copies {P : Table (Fin 3)} {X B C : Fin 3}
    (hc : ∀ i, i = X ∨ i = B ∨ i = C)
    (hx : (P X).count X = 2) (hp : 2 < (P X).length)
    (hb : P B = [B]) (ht : P C = [C]) : HasClass P .I := by
  obtain ⟨hxb,hxc,hbc⟩ := distinct hc
  let f := fun i => if i = B then C else i
  let Q : Table (Fin 3) := fun i => if i = X then (P X).map f else [C]
  have base : Base Q X B C 1 := by
    refine ⟨hc,by decide,?_,?_⟩
    · simp [Q,shifts,Ne.symm hxb,Ne.symm hxc]
    · simp [Q,Ne.symm hxc]
  have cnt (w : List (Fin 3)) : (w.map f).count X = w.count X := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.map_cons,List.count_cons,List.count_cons,ih]
      by_cases hi : i = B
      · subst i;simp [f,Ne.symm hxc,Ne.symm hxb]
      · simp [f,hi]
  have hw := base.correct (by simp [Q,cnt,hx]) (by simp [Q,hp])
  have hi := hw.1
  rw [hw.2 rfl] at hi
  have join (i : Fin 3) : (P i).map f = Q (f i) := by
    rcases hc i with rfl|rfl|rfl
    · simp [f,Q,hxb]
    · simp [f,Q,hb,Ne.symm hxc]
    · simp [f,Q,ht,Ne.symm hbc,Ne.symm hxc]
  apply no_class
  rintro ⟨m,⟨w,hm⟩,hne⟩
  exact hne (funext ((hi m).mp ⟨_,(realizes_map f join).mpr hm⟩))

def select (P : Table (Fin 3)) (X B : Fin 3) :=
  if P B = [B] then Label.I else choose P X B (P B).length

theorem select_sound {P : Table (Fin 3)} {X B C : Fin 3}
    (hc : ∀ i, i = X ∨ i = B ∨ i = C) (h : eligible P X B C) :
    HasClass P (select P X B) := by
  obtain ⟨hx,hp,ht,hb,hl⟩ := h
  unfold select
  split
  next he => exact copies hc hx hp he ht
  next he =>
    have eq := hl.resolve_right he
    have simpS (k : Nat) : shifts P C k = List.replicate k C := by
      induction k with
      | zero => rfl
      | succ k ih => rw [shifts_succ,ht,ih,List.replicate_succ];rfl
    have base : Base P X B C (P B).length := ⟨hc,hb,by rw [simpS];exact eq,ht⟩
    exact (base.correct hx hp).1

def analyze (P : Table (Fin 3)) : Option Label :=
  roles.findSome? fun (X,B,C,_) => if eligible P X B C then some (select P X B) else none

theorem analyze_complete {P : Table (Fin 3)} {X B C : Fin 3}
    (cover : ∀ i, i = X ∨ i = B ∨ i = C) (h : eligible P X B C) :
    ∃ c, analyze P = some c := by
  have hm : (X,B,C,false) ∈ roles :=
    (by decide : ∀ X B C : Fin 3, (∀ i, i = X ∨ i = B ∨ i = C) →
      (X,B,C,false) ∈ roles) X B C cover
  cases he : analyze P with
  | some c => exact ⟨c,rfl⟩
  | none =>
    unfold analyze at he
    have no := List.findSome?_eq_none_iff.mp he _ hm
    simp [h] at no

theorem analyze_sound {P : Table (Fin 3)} {c : Label} (h : analyze P = some c) :
    HasClass P c := by
  unfold analyze at h
  obtain ⟨pre,⟨X,B,C,s⟩,post,hh,hc,_⟩ := List.findSome?_eq_some_iff.mp h
  have hm : (X,B,C,s) ∈ roles := by rw [hh];simp
  have cover : ∀ i, i = X ∨ i = B ∨ i = C :=
    (by decide : ∀ X B C : Fin 3, ∀ s : Bool, (X,B,C,s) ∈ roles →
      ∀ i, i = X ∨ i = B ∨ i = C) X B C s hm
  change (if eligible P X B C then some (select P X B) else none) = some c at hc
  split at hc
  next he => cases hc; exact select_sound cover he
  next => contradiction

end ClockSpectra.Singleton
