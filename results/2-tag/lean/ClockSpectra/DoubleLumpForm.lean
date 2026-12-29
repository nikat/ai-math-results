import ClockSpectra.DoubleLumpCore

/-! Counting the two kinds of blocks across paired physical sections. -/
namespace ClockSpectra.DoubleLump
open Profile

def nothing : Vec := fun _ => 0
def unit (i : Bool) : Vec := fun j => if j=i then 1 else 0
def plus (c d : Vec) : Vec := fun i => c i+d i

inductive Form (f : Frame) : W → Vec → Prop
  | copies (n) : Form f (C n) nothing
  | atom (i) : Form f (f i) (unit i)
  | cat {w v c d} : Form f w c → Form f v d → Form f (w++v) (plus c d)

variable {P : Rules} {f g : Frame} {w v : W} {c d : Vec} {i : Bool}

theorem Form.pad (h : Form f w c) (l u) : Form f (DoubleLump.pad l w u) c := by
  have hm : plus (plus nothing c) nothing=c := by funext i;simp [plus,nothing]
  rw [←hm]
  exact ((Form.copies _).cat h).cat (Form.copies _)

theorem Form.expand_len (h : Form f w c) (hf : Valid P f) (i : Bool) :
    (expand P w).length=w.length+E P f i*c i+E P f (!i)*c (!i) := by
  induction h with
  | copies n => simp [expand_C hf.copy,nothing]
  | atom j =>
    change H P f j=_
    rw [hf.eq j]
    cases i <;> cases j <;> simp [unit]
  | cat _ _ ih jh =>
    rw [expand_add,List.length_append,List.length_append,ih,jh]
    simp only [plus,Nat.mul_add]
    omega

abbrev Law := Vec → Vec → Vec → Prop

def RealizesLaw (P : Rules) (f g : Frame) (R : Law) : Prop :=
  ∀ i x, ∃ c d, Form g (child P x (f i)) c ∧ Form g (child P (!x) (f i)) d ∧ R (unit i) c d

structure Linear (R : Law) : Prop where
  zero : R nothing nothing nothing
  add : ∀ {c d x y z t}, R c x y → R d z t → R (plus c d) (plus x z) (plus y t)

theorem Form.children (h : Form f w c) (hp : P 2=[2]) {R : Law}
    (hr : RealizesLaw P f g R) (hl : Linear R) (x : Bool) :
    ∃ a b, Form g (child P x w) a ∧ Form g (child P (!x) w) b ∧ R c a b := by
  induction h generalizing x with
  | copies n =>
    rw [child_C hp,child_C hp]
    exact ⟨_,_,Form.copies _,Form.copies _,hl.zero⟩
  | atom i => exact hr i x
  | @cat w v c d _ _ ih jh =>
    obtain ⟨a,b,ha,hb,had⟩ := ih x
    obtain ⟨e,t,he,ht,het⟩ := jh (x ^^ root P w)
    rw [child_add,child_add,show ((!x) ^^ root P w)=(!(x ^^ root P w)) by
      cases x <;> cases root P w <;> rfl]
    exact ⟨_,_,ha.cat he,hb.cat ht,hl.add had het⟩

theorem step {x : Bool} (h : Realizes P (expand P w) zero) :
    Realizes P (expand P (child P x w)) zero := by
  change Realizes P ((stripe x (expand P w)).flatMap P) zero
  rw [←sweep_stripe]
  exact realizes_step h x

def Bad (P : Rules) (f : Frame) : Prop :=
  ∀ w c, Form f w c → Realizes P (expand P w) zero → ∀ i, c i%2=0

def scatter : Law := fun c a b => ∀ i, a i + b i = c i

theorem gather {m : Vec} (lump : ∀ i, Lump P f i (m i)) :
    RealizesLaw P f (next f m) scatter := by
  intro i x
  obtain ⟨z,l,u,v,ha,hb⟩ := (lump i).data
  change child P z (f i)=pad l (next f m i) u at ha
  by_cases hx : x=z
  · subst x
    rw [ha,hb]
    exact ⟨_,_,(Form.atom _).pad _ _,Form.copies _,fun j => by simp [nothing]⟩
  · have he : x=(!z) := by cases x <;> cases z <;> simp_all
    rw [he,Bool.not_not,ha,hb]
    exact ⟨_,_,Form.copies _,(Form.atom _).pad _ _,fun j => by simp [nothing]⟩

theorem scatter_linear : Linear scatter := by
  refine ⟨fun _ => rfl,?_⟩
  intro c d x y z t hx hz i
  simp only [plus]
  have := hx i
  have := hz i
  omega

theorem Bad.up {m : Vec} (h : Bad P (next f m)) (hf : Valid P f)
    (lump : ∀ i, Lump P f i (m i)) : Bad P f := by
  intro w c hw he i
  obtain ⟨a,b,ha,hb,ht⟩ := hw.children hf.copy (gather lump) scatter_linear false
  have := h _ _ ha (step he) i
  have := h _ _ hb (step he) i
  rw [←ht i]
  omega

end ClockSpectra.DoubleLump
