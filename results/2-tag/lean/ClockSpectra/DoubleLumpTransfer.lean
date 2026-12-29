import ClockSpectra.DoubleLumpForm
import ClockSpectra.PeriodGrade3

/-! Transferring boundedness, finite displacement depth, and the
obstruction from odd identities through a frame change. -/
namespace ClockSpectra.DoubleLump
open Profile PeriodTable Same
variable {P : Rules} {f g : Frame}

def Lift (P : Rules) (f g : Frame) : Prop :=
  ∀ i, ∃ z l u v, child P z (f i)=pad l (g i) u ∧ child P (!z) (f i)=C v

def Good (P : Rules) (f : Frame) : Prop :=
  ∀ i, Bounded P (expand P (f i)) ∧ ThirdGrade (op P true (expand P (f i)))

theorem Bad.lift (h : Bad P g) (hp : P 2=[2]) (hl : Lift P f g) : Bad P f := by
  have hr : RealizesLaw P f g scatter := by
    intro i x
    obtain ⟨z,l,u,v,ha,hb⟩ := hl i
    by_cases hx : x=z
    · subst x
      rw [ha,hb]
      exact ⟨_,_,(Form.atom _).pad _ _,Form.copies _,fun j => by simp [nothing]⟩
    · have he : x=(!z) := by cases x <;> cases z <;> simp_all
      rw [he,Bool.not_not,ha,hb]
      exact ⟨_,_,Form.copies _,(Form.atom _).pad _ _,fun j => by simp [nothing]⟩
  intro w c hw he i
  obtain ⟨a,b,ha,hb,ht⟩ := hw.children hp hr scatter_linear false
  have := h _ _ ha (step he) i
  have := h _ _ hb (step he) i
  rw [←ht i]
  omega

theorem copy_action (hp : P 2=[2]) : op P true [2] = T 1 := by
  funext p i
  induction i generalizing p with
  | zero =>
    change (true ^^ ((true ^^ p 0) ^^ true)) = _
    simp [T,digit]
  | succ i ih =>
    obtain ⟨x,q,rfl⟩ : ∃ x q, p = prepend x q := by
      refine ⟨p 0,shift p,?_⟩; funext j; cases j <;> rfl
    rw [op_step,T_step]
    cases x
    · change op P true [] q i = T 0 q i
      rw [op_nil,T_zero]
    · change op P true (P 2++[]) q i = T 1 q i
      rw [hp,List.append_nil];exact ih q

theorem copies_good (hp : P 2=[2]) (n : Nat) :
    Bounded P (C n) ∧ ThirdGrade (op P true (C n)) := by
  have hc : Bounded P [2] := by
    refine ⟨1,fun xs => ?_⟩
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      cases x <;> simp [run,sweep,hp,ih]
  induction n with
  | zero =>
    refine ⟨(realizes_nil P).1,?_⟩
    change ThirdGrade (op P true [])
    rw [op_nil,←T3_zero];exact .unit _
  | succ n ih =>
    rw [←C_add,op_append]
    exact ⟨bounded_append.mpr ⟨ih.1,hc⟩,ih.2.comp
      (show ThirdGrade (op P true [2]) by rw [copy_action hp,←T3_three];exact .unit _)⟩

theorem Good.up (h : Good P g) (hp : P 2=[2]) (hl : Lift P f g) : Good P f := by
  intro i
  have each (x : Bool) :
      Bounded P (sweep P x (expand P (f i))) ∧
      ThirdGrade (op P true (sweep P x (expand P (f i)))) := by
    rw [sweep_stripe]
    change Bounded P (expand P (child P x (f i))) ∧ ThirdGrade (op P true (expand P (child P x (f i))))
    obtain ⟨z,l,u,v,ha,hb⟩ := hl i
    by_cases hx : x=z
    · rw [hx,ha,pad,expand_add,expand_add,expand_C hp,expand_C hp,op_append,op_append]
      obtain ⟨hb,hg⟩ := h i
      obtain ⟨hl,hl'⟩ := copies_good hp l
      obtain ⟨hu,hu'⟩ := copies_good hp u
      exact ⟨bounded_append.mpr ⟨bounded_append.mpr ⟨hl,hb⟩,hu⟩,(hl'.comp hg).comp hu'⟩
    · have he : x=(!z) := by cases x <;> cases z <;> simp_all
      rw [he,hb,expand_C hp]
      exact copies_good hp v
  constructor
  · obtain ⟨b,hb⟩ := (each false).1
    obtain ⟨c,hc⟩ := (each true).1
    refine ⟨b+c+(expand P (f i)).length,fun xs => ?_⟩
    cases xs with
    | nil => rw [run];omega
    | cons x xs =>
      rw [run]
      have := hb xs
      have := hc xs
      cases x <;> omega
  · apply ThirdGrade.node (r:=root P (f i)) _ (each true).2 (each false).2
    intro x p
    rw [op_step];cases x <;> rfl

def initial : Frame := fun i => [if i then 1 else 0]

theorem initial_form (w : W) : Form initial w (fun i => if i then w.count 1 else w.count 0) := by
  induction w with
  | nil =>
    rw [show (fun i : Bool => if i then ([]:W).count 1 else ([]:W).count 0) = nothing by
      funext x;cases x <;> rfl]
    exact Form.copies 0
  | cons i w ih =>
    have he : Form initial [i] (fun x => if x then [i].count 1 else [i].count 0) := by
      match i with
      | 0 =>
        rw [show (fun i : Bool => if i then ([0]:W).count 1 else ([0]:W).count 0) = unit false by
          funext x;cases x <;> rfl]
        exact Form.atom false
      | 1 => exact Form.atom true
      | 2 =>
        rw [show (fun i : Bool => if i then ([2]:W).count 1 else ([2]:W).count 0) = nothing by
          funext x;cases x <;> rfl]
        exact Form.copies 1
    have h := he.cat ih
    rw [show (fun x : Bool => if x then (i::w).count 1 else (i::w).count 0) =
      plus (fun x => if x then [i].count 1 else [i].count 0)
        (fun x => if x then w.count 1 else w.count 0) by
          funext x;cases x <;> simp [plus,List.count_cons,Nat.add_comm]]
    exact h

theorem Bad.classI (h : Bad P initial) (hf : Valid P initial) : HasClass P .I := by
  have even (j) (hj : TokenLength P zero j) : j%2=0 := by
    obtain ⟨w,rfl,hw⟩ := hj
    have he := initial_form w
    have hp : parity (expand P w)=false := hw.2 []
    have hl := he.expand_len hf false
    obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero (h _ _ he hw false)
    obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero (h _ _ he hw true)
    rw [ha,Bool.not_false,hb,Nat.mul_left_comm _ 2,Nat.mul_left_comm (E P initial true) 2] at hl
    simp [parity] at hp
    omega
  apply Binary.classI
  intro hp
  obtain ⟨n,hn,hm⟩ := (pulse_iff_consecutive P).mp hp
  have := even _ hn
  have := even _ hm
  omega


theorem pad_child (hf : Valid P f)
    (hs : ∀ i x, ∃ j l u, child P x (f i) = pad l (f j) u)
    (i x : Bool) (l u : Nat) :
    ∃ j a b, child P x (pad l (f i) u)=pad a (f j) b := by
  obtain ⟨j,a,b,he⟩ := hs i (x ^^ root P (C l))
  rw [pad,child_add,child_add,child_C hf.copy,child_C hf.copy,he,pad]
  rw [←List.append_assoc (C _) (C _ ++ _) _,←List.append_assoc (C _) (C _) _,C_add]
  rw [List.append_assoc _ (C b) _,C_add]
  exact ⟨_,_,_,rfl⟩

theorem frame_bounded (hf : Valid P f)
    (hs : ∀ i x, ∃ j l u, child P x (f i) = pad l (f j) u) :
    ∀ i, Bounded P (expand P (f i)) := by
  let M := H P f false+H P f true
  have le (i) : H P f i ≤ M := by unfold M;cases i <;> omega
  have less (i l u) (h : (pad l (f i) u).length ≤ M) :
      (expand P (pad l (f i) u)).length ≤ 2*M := by
    have ht := le i
    unfold H at ht
    simp only [pad,expand_add,expand_C hf.copy,List.length_append] at h ⊢
    omega
  have all (xs : List Bool) (i l u) (h : (pad l (f i) u).length ≤ M) :
      (run P (expand P (pad l (f i) u)) xs).length ≤ 2*M := by
    induction xs generalizing i l u with
    | nil => exact less i l u h
    | cons x xs ih =>
      have hx := less i l u h
      obtain ⟨j,a,b,he⟩ := pad_child hf hs i x l u
      rw [run,sweep_stripe]
      change (run P (expand P (child P x (pad l (f i) u))) xs).length ≤ 2*M
      rw [he]
      apply ih
      rw [←he]
      have he' := stripe_lengths (expand P (pad l (f i) u))
      unfold child
      cases x <;> omega
  intro i
  refine ⟨2*M,fun xs => ?_⟩
  have he : pad 0 (f i) 0=f i := by simp [pad,C]
  have ht := hf.positive i
  have := le i
  have hh := all xs i 0 0 (by rw [he];omega)
  rwa [he] at hh

end ClockSpectra.DoubleLump
