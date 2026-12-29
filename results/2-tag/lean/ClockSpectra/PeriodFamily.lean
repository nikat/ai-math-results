import ClockSpectra.PeriodCarry
/-! Effective semilinear sets, including finite repetition. -/
namespace ClockSpectra.Linear
structure Piece (ι : Type) where
  base : V ι
  rays : List (V ι)
abbrev Family (ι : Type) := List (Piece ι)
variable {ι : Type}
def Point (p : Piece ι) (v : V ι) : Prop := ∃ t, Span p.rays t ∧ v = plus p.base t
def Hit (L : Family ι) (v : V ι) : Prop := ∃ p ∈ L, Point p v
def member (I : Index ι) (L : Family ι) (v : V ι) : Bool :=
  L.any fun p => check I p.rays (sub v p.base)
def single (v : V ι) : Family ι := [⟨v,[]⟩]
def prod (L M : Family ι) : Family ι :=
  L.flatMap fun p => M.map fun q => ⟨plus p.base q.base, p.rays ++ q.rays⟩

variable {v w x : V ι} {p : Piece ι} {L M : Family ι}

theorem member_iff {I : Index ι} : member I L v = true ↔ Hit L v := by
  simp only [member,List.any_eq_true,check_iff,Hit,Point]
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨_,hp,_,h,by funext i;simp [sub,plus];omega⟩
  · rintro ⟨p,hp,t,ht,rfl⟩
    exact ⟨_,hp,by rw [show sub (plus p.base t) p.base = t by funext i;simp [sub,plus];omega];exact ht⟩

@[simp] theorem hit_single : Hit (single x) v ↔ v = x := by
  simp [Hit,single,Point]

@[simp] theorem hit_nil : ¬ Hit [] v := by simp [Hit]

theorem hit_cons : Hit (p::L) v ↔ Point p v ∨ Hit L v := by
  simp [Hit,or_and_right,exists_or]

theorem hit_union : Hit (L++M) v ↔ Hit L v ∨ Hit M v := by
  simp [Hit,or_and_right,exists_or]

theorem hit_prod : Hit (prod L M) v ↔ ∃ u w, Hit L u ∧ Hit M w ∧ v = plus u w := by
  constructor
  · rintro ⟨p,hp,t,ht,rfl⟩
    obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    obtain ⟨u,w,hu,hw,rfl⟩ := span_append.mp ht
    exact ⟨_,_,⟨_,ha,_,hu,rfl⟩,⟨_,hb,_,hw,rfl⟩,by funext i; simp [plus];omega⟩
  · rintro ⟨u,w,⟨a,ha,y,hy,rfl⟩,⟨b,hb,z,hz,rfl⟩,rfl⟩
    refine ⟨_,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,
      _,span_append.mpr ⟨_,_,hy,hz,rfl⟩,?_⟩
    funext i;simp [plus];omega

inductive Many (R : V ι → Prop) : V ι → Prop where
  | nil : Many R nilV
  | step {v w : V ι} : R v → Many R w → Many R (plus v w)
variable {R S : V ι → Prop}
theorem Many.add (h : Many R v) (g : Many R w) : Many R (plus v w) := by
  induction h with
  | nil => simpa using g
  | step a _ ih => rw [plus_assoc];exact .step a ih

theorem Many.map (h : Many R v) (f : ∀ v, R v → S v) : Many S v := by
  induction h with
  | nil => exact .nil
  | step a _ ih => exact .step (f _ a) ih

theorem many_cons : Many (Hit (p::L)) v ↔
    ∃ u w, Many (Point p) u ∧ Many (Hit L) w ∧ v = plus u w := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨_,_,.nil,.nil,by simp⟩
    | @step x y h _ ih =>
      obtain ⟨u,w,hu,hw,rfl⟩ := ih
      rcases hit_cons.mp h with h|h
      · exact ⟨_,_,.step h hu,hw,(plus_assoc ..).symm⟩
      · exact ⟨_,_,hu,.step h hw,by funext i;simp [plus];omega⟩
  · rintro ⟨u,w,hu,hw,rfl⟩
    exact (hu.map (fun _ h => hit_cons.mpr (.inl h))).add
      (hw.map (fun _ h => hit_cons.mpr (.inr h)))

def repeatPiece (p : Piece ι) : Family ι :=
  single nilV ++ [⟨p.base,p.base::p.rays⟩]

theorem repeat_iff : Hit (repeatPiece p) v ↔ Many (Point p) v := by
  rw [repeatPiece,hit_union,hit_single,hit_cons]
  simp only [hit_nil,or_false,Point,span_cons]
  constructor
  · rintro (rfl|⟨u,⟨n,w,hw,rfl⟩,rfl⟩)
    · exact .nil
    · induction n with
      | zero =>
        rw [show scale 0 p.base = nilV by funext i;simp [scale,nilV],zero_plus]
        have h : Point p (plus p.base w) := ⟨_,hw,rfl⟩
        simpa using Many.step h .nil
      | succ n ih =>
        have h : Point p p.base := ⟨_,span_zero _,by simp⟩
        have eq : plus (scale (n+1) p.base) w = plus p.base (plus (scale n p.base) w) := by
          funext i;simp [plus,scale,Int.add_mul];omega
        rw [eq]
        exact .step h ih
  · intro h
    induction h with
    | nil => exact .inl rfl
    | @step a b ha _ ih =>
      obtain ⟨t,ht,rfl⟩ := ha
      right
      rcases ih with rfl|⟨u,⟨n,w,hw,rfl⟩,rfl⟩
      · exact ⟨t,⟨0,t,ht,by funext i;simp [plus,scale]⟩,by simp⟩
      · refine ⟨_,⟨n+1,_,ht.add hw,rfl⟩,?_⟩
        funext i;simp [plus,scale,Int.add_mul];omega

def star : Family ι → Family ι
  | [] => single nilV
  | p::L => prod (repeatPiece p) (star L)

theorem hit_star : Hit (star L) v ↔ Many (Hit L) v := by
  induction L generalizing v with
  | nil =>
    rw [star,hit_single]
    constructor
    · rintro rfl;exact .nil
    · intro h
      cases h with
      | nil => rfl
      | step a _ => exact False.elim (hit_nil a)
  | cons p L ih => simp only [star,hit_prod,repeat_iff,ih,many_cons]
end ClockSpectra.Linear
