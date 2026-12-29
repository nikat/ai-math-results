import ClockSpectra.PeriodGraph
/-! A finite weighted transducer. -/
namespace ClockSpectra.Linear
variable {A Q ι : Type}

def tabulate [DecidableEq A] (ys : List A) : List A → List (A → A)
  | [] => [id]
  | x::xs => (tabulate ys xs).flatMap fun f =>
      ys.map (fun y => fun i => if i = x then y else f i)

theorem tabulate_mem [DecidableEq A] (Y : Index A) (l : List A) (f : A → A) :
    ∃ g ∈ tabulate Y.all l, ∀ i ∈ l, g i = f i := by
  induction l with
  | nil => exact ⟨id,by simp [tabulate],by simp⟩
  | cons x l ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨_,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨_,Y.covers (f x),rfl⟩⟩,?_⟩
    intro i hi
    by_cases e : i=x
    · simp [e]
    · simp [e,h i ((List.mem_cons.mp hi).resolve_left e)]

def maps [DecidableEq A] (I : Index A) : Index (A → A) :=
  ⟨tabulate I.all I.all,by
    intro f
    obtain ⟨g,hg,h⟩ := tabulate_mem I I.all f
    rwa [←show g = f from funext fun i => h i (I.covers i)]⟩

def eqDec (I : Index A) [DecidableEq Q] (f g : A → Q) : Decidable (f=g) :=
  decidable_of_iff (I.all.all (fun i => decide (f i = g i)) = true) (by
    simp only [List.all_eq_true,decide_eq_true_eq]
    exact ⟨fun h => funext fun i => h i (I.covers i),by rintro rfl; simp⟩)

structure Machine (A Q ι : Type) where
  letters : Index A
  states : Unit → Index Q
  next : Q → A → Q
  weight : Q → A → V ι

namespace Machine
variable (M : Machine A Q ι)

def run (x : Q) : List A → Q
  | [] => x
  | a::l => run (M.next x a) l

def total (x : Q) : List A → V ι
  | [] => nilV
  | a::l => plus (M.weight x a) (total (M.next x a) l)

variable [DecidableEq Q] {x y : Q} {v : V ι}

def edges (x y : Q) : Family ι :=
  M.letters.all.flatMap fun a => if M.next x a = y then single (M.weight x a) else []

theorem hit_edge : Hit (M.edges x y) v ↔ ∃ a, M.next x a = y ∧ v = M.weight x a := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨a,_,hm⟩ := List.mem_flatMap.mp hp
    split at hm
    next he => exact ⟨_,he,hit_single.mp ⟨_,hm,h⟩⟩
    next => contradiction
  · rintro ⟨a,rfl,rfl⟩
    obtain ⟨p,hp,h⟩ := hit_single.mpr (rfl : M.weight x a = M.weight x a)
    exact ⟨_,List.mem_flatMap.mpr ⟨_,M.letters.covers a,by simpa using hp⟩,h⟩

theorem path_run (h : Path M.edges (M.states ()).all x y v) :
    ∃ w, M.run x w = y ∧ M.total x w = v := by
  induction h with
  | one e =>
    obtain ⟨a,rfl,rfl⟩ := M.hit_edge.mp e
    exact ⟨[a],rfl,plus_zero _⟩
  | step e _ _ ih =>
    obtain ⟨a,rfl,rfl⟩ := M.hit_edge.mp e
    obtain ⟨w,rfl,rfl⟩ := ih
    exact ⟨a::w,rfl,rfl⟩

theorem run_path (w : List A) (hne : w ≠ []) :
    Path M.edges (M.states ()).all x (M.run x w) (M.total x w) := by
  induction w generalizing x with
  | nil => contradiction
  | cons a w ih =>
    have e := (M.hit_edge (x:=x)).mpr ⟨a,rfl,rfl⟩
    cases w with
    | nil => rw [total,total,plus_zero];exact .one e
    | cons b l => exact .step e ((M.states ()).covers _) (ih (by simp))

def image (x y : Q) : Family ι :=
  (if x = y then single nilV else []) ++ paths M.edges (M.states ()).all x y

theorem image_iff : Hit (M.image x y) v ↔ ∃ w, M.run x w = y ∧ M.total x w = v := by
  rw [image,hit_union,hit_paths]
  constructor
  · rintro (h|h)
    · split at h
      next e => exact ⟨[],e,(hit_single.mp h).symm⟩
      next => exact False.elim (hit_nil h)
    · exact M.path_run h
  · rintro ⟨w,rfl,rfl⟩
    by_cases h : w = []
    · subst w;left;simp [run,total]
    · exact .inr (M.run_path w h)

end Machine
end ClockSpectra.Linear
