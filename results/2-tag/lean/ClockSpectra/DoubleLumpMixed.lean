import ClockSpectra.DoubleLumpTransfer

/-! A single split in a frame forces both block counts of every identity
to be even by the mixed-stripe arithmetic. -/
namespace ClockSpectra.DoubleLump
open Profile
variable {P : Rules} {f : Frame} {i : Bool} {m : Nat}

def cross (i : Bool) : Law := fun c a b =>
  a (!i)=c i ∧ b (!i)=c i ∧ a i+b i=2*c (!i) ∧ a i%2=0 ∧ b i%2=0

theorem cross_linear (i : Bool) : Linear (cross i) := by
  refine ⟨by simp [cross,nothing],?_⟩
  intro c d x y z t hx hz
  simp only [cross,plus] at hx hz ⊢
  omega

theorem cross_law (hs : Split P f i) (hl : Lump P f (!i) m) :
    RealizesLaw P f f (cross i) := by
  intro j x
  by_cases he : j=i
  · subst j
    obtain ⟨l,u,ha⟩ := hs x
    obtain ⟨k,v,hb⟩ := hs (!x)
    rw [ha,hb]
    exact ⟨_,_,(Form.atom _).pad _ _,(Form.atom _).pad _ _,
      by cases i <;> simp [cross,unit]⟩
  have he' : j=(!i) := by cases j <;> cases i <;> simp_all
  subst j
  obtain ⟨z,l,u,v,ha,hb⟩ := hl.data
  have ht : Form f (core (f (!(!i))) m) (plus (plus (unit (!(!i))) nothing) (unit (!(!i)))) :=
    ((Form.atom _).cat (Form.copies _)).cat (Form.atom _)
  by_cases hx : x=z
  · subst x
    rw [ha,hb]
    exact ⟨_,_,ht.pad _ _,Form.copies _,by cases i <;> simp [cross,unit,plus,nothing]⟩
  · have ex : x=(!z) := by cases x <;> cases z <;> simp_all
    rw [ex,Bool.not_not,ha,hb]
    exact ⟨_,_,Form.copies _,ht.pad _ _,by cases i <;> simp [cross,unit,plus,nothing]⟩

def family (P : Rules) (f : Frame) (i : Bool) : Trace.Family := fun k l m =>
  ∃ w c, Form f w c ∧ Realizes P (expand P w) zero ∧ c i=k ∧ c (!i)=l ∧ w.length=m

theorem mixed_steps (hf : Valid P f) (hs : Split P f i) (hl : Lump P f (!i) m) :
    Trace.MixedSteps (family P f i) (E P f i) (E P f (!i)) := by
  rintro k l m ⟨w,c,hw,he,rfl,rfl,rfl⟩
  obtain ⟨a,b,ha,hb,ha',hb',hx,hx',hy'⟩ :=
    hw.children hf.copy (cross_law hs hl) (cross_linear i) false
  have hp : parity (expand P w)=false := he.2 []
  have ht := stripe_lengths (expand P w)
  have hs := hw.expand_len hf i
  simp [parity] at hp
  exact ⟨a i,b i,(child P false w).length,⟨_,_,ha,step he,rfl,ha',rfl⟩,
    ⟨_,_,hb,step he,rfl,hb',by unfold child;simp only [Bool.not_false];omega⟩,
    hx,by unfold child;omega,hx',hy'⟩

theorem mixed_bad (hf : Valid P f) (hs : Split P f i) (hl : Lump P f (!i) m) :
    Bad P f := by
  intro w c hw he j
  have h := Trace.Mixed.force (Trace.Mixed.doubleLaw (mixed_steps hf hs hl))
    (by have := hf.epos i;omega) (fun _ => rfl) (c i) (c (!i)) w.length ⟨_,_,hw,he,rfl,rfl,rfl⟩
  cases i <;> cases j <;> simp at h ⊢ <;> omega

end ClockSpectra.DoubleLump
