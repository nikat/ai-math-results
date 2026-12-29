import ClockSpectra.GeneralSameCriterion
import ClockSpectra.GeneralReflect

/-!
# Recognition when the two source copies share a stripe

The arithmetic test is the criterion in Section 6.2 of the triangular
appendix. The proof for the negative cases uses a finite partition
argument for the displacement averages. The positive branch includes
the exact finite checks for all eight small profiles.
-/
namespace ClockSpectra.Same
open Opposite

variable {α : Type} [DecidableEq α] {P : Table α} {X Y E : α}
  {s z : Bool} {l m u v : Nat}

def raw (P : Table α) (X Y E : α) (s z : Bool) (l m u v : Nat) : Prop :=
  P E = [] ∧ parity (P Y) = true ∧
    (∀ x, reduced E (s ^^ x) (P Y) = if x then [Y] else []) ∧
    reduced E (s ^^ z) (P X) = List.replicate l Y ++ X :: (List.replicate m Y ++ X :: List.replicate u Y) ∧
    reduced E (s ^^ (!z)) (P X) = List.replicate v Y

instance (P : Table α) (X Y E : α) (s z : Bool) (l m u v : Nat) :
    Decidable (raw P X Y E s z l m u v) := by unfold raw; infer_instance

private theorem reduce_sweep (he : P E = []) (x : Bool) (w : List α) :
    sweep P x w = (reduced E x w).flatMap P := by
  rw [sweep_stripe,reduced]
  generalize stripe x w = t
  induction t with
  | nil => rfl
  | cons i t ih =>
    by_cases hi : i = E
    · subst i
      simp [he,ih]
    · simp [hi,ih]

theorem raw.data (hr : raw P X Y E s z l m u v) (cover : ∀ i, i = X ∨ i = Y ∨ i = E) :
    Data P X Y E s ⟨z,l,m,u,v⟩ := by
  obtain ⟨he,ho,hl,ha,hi⟩ := hr
  refine ⟨cover,he,ho,?_,fun x => ?_,fun x => ?_⟩
  · intro hx
    simp [hx,reduced,stripe] at ha
  · rw [reduce_sweep he,hl]
    cases x <;> simp
  · rw [reduce_sweep he]
    change _ = if x = z then pairBlock P X Y l m u else shifts P Y v
    by_cases hx : x = z
    · subst x; rw [ha]; simp [pairBlock,shifts]
    · obtain rfl : x = !z := by cases x <;> cases z <;> simp_all
      rw [hi]; simp [shifts]

def runLen (X : α) (w : List α) := (w.takeWhile (fun i => i != X)).length

def decode (P : Table α) (X E : α) (s z : Bool) : Shape :=
  let w := reduced E (s ^^ z) (P X)
  let l := runLen X w
  let m := runLen X (w.drop (l+1))
  ⟨z,l,m,w.length-(l+m+2),(reduced E (s ^^ (!z)) (P X)).length⟩

theorem raw.recover (hr : raw P X Y E s z l m u v) (hne : X ≠ Y) :
    decode P X E s z = ⟨z,l,m,u,v⟩ := by
  have aux (i : Nat) (w : List α) : runLen X (List.replicate i Y ++ X :: w) = i := by
    unfold runLen
    induction i with
    | zero => simp
    | succ i ih => simp [List.replicate_succ, Ne.symm hne]
  have drop (i : Nat) (w : List α) : (List.replicate i Y ++ X :: w).drop (i+1) = w := by
    induction i with
    | zero => rfl
    | succ i ih => simp [List.replicate_succ,ih]
  simp only [decode,hr.2.2.2.1,hr.2.2.2.2,aux,drop]
  simp
  omega


private def attempt (P : Table (Fin 3)) (role : Role × Bool) : Option Label :=
  let ((X,Y,E,s),z) := role
  let b := decode P X E s z
  if raw P X Y E s z b.l b.m b.u b.v then some (b.classOf (parity (P X))) else none

private def opts := roles.flatMap fun t => [(t,false),(t,true)]
private theorem mem_opts {x : Role} {b : Bool} : (x,b) ∈ opts ↔ x ∈ roles := by
  constructor
  · intro hm
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hm
    simp at h
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact ht
  · exact fun hx => List.mem_flatMap.mpr ⟨x,hx,by cases b <;> simp⟩

def analyze (P : Table (Fin 3)) : Option Label :=
  (opts).findSome? (attempt P)

theorem analyze_complete {P : Table (Fin 3)} {X Y E : Fin 3}
    (cover : ∀ i, i = X ∨ i = Y ∨ i = E) (hr : raw P X Y E s z l m u v) :
    ∃ c, analyze P = some c := by
  have aux : (X,Y,E,s) ∈ roles ∧ X ≠ Y :=
    (by decide : ∀ X Y E : Fin 3, ∀ s : Bool, (∀ i, i = X ∨ i = Y ∨ i = E) →
      (X,Y,E,s) ∈ roles ∧ X ≠ Y) X Y E s cover
  have hm : ((X,Y,E,s),z) ∈ opts :=
    mem_opts.mpr aux.1
  unfold analyze
  cases he : (opts).findSome? (attempt P) with
  | some c => exact ⟨c,rfl⟩
  | none =>
    have ht := List.findSome?_eq_none_iff.mp he _ hm
    simp [attempt,hr.recover aux.2,hr] at ht

theorem analyze_sound {P : Table (Fin 3)} {c : Label} (h : analyze P = some c) :
    HasClass P c ∧ ∀ m, space c m → ∃ k, k ≤ 7 ∧ ProgramLength P m k := by
  obtain ⟨pre,⟨⟨X,Y,E,s⟩,z⟩,post,hroles,hc,_⟩ := List.findSome?_eq_some_iff.mp h
  have hm : ((X,Y,E,s),z) ∈ opts := by rw [hroles]; simp
  have cover : ∀ i, i = X ∨ i = Y ∨ i = E :=
    (by decide : ∀ X Y E : Fin 3, ∀ s : Bool, (X,Y,E,s) ∈ roles →
      ∀ i, i = X ∨ i = Y ∨ i = E) X Y E s (mem_opts.mp hm)
  simp only [attempt] at hc
  split at hc
  next hr =>
    cases hc
    have hp : Data P X Y E s (decode P X E s z) := raw.data hr cover
    exact ⟨hp.exact_class,hp.program⟩
  next => contradiction

end ClockSpectra.Same
