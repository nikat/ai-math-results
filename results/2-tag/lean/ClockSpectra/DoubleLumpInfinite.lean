import ClockSpectra.DoubleLumpTransfer
import ClockSpectra.DoubleLumpDescent

/-! The arithmetic defect halves at each simultaneous descent. When
both defects vanish the actual blocks grow without bound. -/
namespace ClockSpectra.DoubleLump
open Profile
variable {P : Rules} {f g : Frame} {a : Vec}

def defect (e d : Vec) (i : Bool) : Int :=
  15*(d i:Int)-4*(e i:Int)-16*(e (!i):Int)
def height (e d : Vec) :=
  (defect e d false).natAbs + (defect e d true).natAbs
def nextD (e d : Vec) : Vec := fun i => d i/2 + 2*e i
def nextE (e : Vec) : Vec := fun i => 2*e (!i)

theorem next_pair (h : Valid P f) (hl : ∀ i, Lump P f i (a i))
    (hd : ∀ i, D P f a i%2=0) :
    ∃ b, (∀ i, Lump P (next f a) i (b i)) ∧
      D P (next f a) b = nextD (E P f) (D P f a) ∧ E P (next f a) = nextE (E P f) := by
  obtain ⟨u,hu,eu⟩ := next_lump h hl false (hd false)
  obtain ⟨v,hv,ev⟩ := next_lump h hl true (hd true)
  refine ⟨fun i => if i then v else u,?_,?_,funext (next_E h.copy f a)⟩
  · intro i;cases i
    · exact hu
    · exact hv
  · funext i;cases i
    · exact eu
    · exact ev

theorem height_step {e d : Vec} (hd : ∀ i, d i%2=0) :
    2*height (nextE e) (nextD e d)=height e d := by
  have eq (i : Bool) : 2*(defect (nextE e) (nextD e d) i).natAbs=(defect e d i).natAbs := by
    rw [show 2=(2:Int).natAbs from rfl,←Int.natAbs_mul]
    congr 1
    have := hd i
    simp [defect,nextD,nextE]
    omega
  rw [height,height,Nat.mul_add,eq,eq]

theorem height_locked {e d : Vec} (hz : height e d=0) (i : Bool) : d i%2=0 := by
  have he : defect e d i=0 := by unfold height at hz;cases i <;> omega
  unfold defect at he
  omega

theorem lift_grow (_h : Valid P f) (hl : ∀ i, Lump P f i (a i))
    (i : Bool) (ys : List Bool) :
    ∃ xs, (run P (expand P (next f a i)) ys).length ≤
      (run P (expand P (f i)) xs).length := by
  obtain ⟨z,l,u,_,ha,_⟩ := (hl i).data
  obtain ⟨xs,hx⟩ := feed_surjective P (expand P (C l)) ys
  refine ⟨z::xs,?_⟩
  rw [run,sweep_stripe]
  change _ ≤ (run P (expand P (child P z (f i))) xs).length
  rw [ha,pad,expand_add,expand_add,run_append,run_append,hx,
      List.length_append,List.length_append]
  unfold next
  omega

theorem locked (h : Valid P f) (hl : ∀ i, Lump P f i (a i))
    (hz : height (E P f) (D P f a)=0) (n : Nat) (i : Bool) :
    ∃ xs, n+min (H P f false) (H P f true) ≤ (run P (expand P (f i)) xs).length := by
  induction n generalizing f a i with
  | zero =>
    refine ⟨[],?_⟩
    rw [run,Nat.zero_add]
    change _ ≤ H P f i
    cases i <;> omega
  | succ n ih =>
    obtain ⟨b,hb,ed,ee⟩ := next_pair h hl (height_locked hz)
    have hm : height (E P (next f a)) (D P (next f a) b) = 0 := by
      rw [ed,ee]
      have ht := height_step (e:=E P f) (height_locked hz)
      omega
    obtain ⟨ys,hy⟩ := ih (h.next a) hb hm i
    obtain ⟨xs,hx⟩ := lift_grow h hl i ys
    have := h.positive true
    have := h.positive false
    rw [next_H h.copy,next_H h.copy,Bool.not_true,Bool.not_false] at hy
    exact ⟨xs,by omega⟩

theorem infinite_bad (h : Valid P f) (hl : ∀ i, Lump P f i (a i))
    (hz : height (E P f) (D P f a)=0) : Bad P f := by
  have neg (i : Bool) : ¬Bounded P (expand P (f i)) := by
    rintro ⟨b,hb⟩
    obtain ⟨xs,hx⟩ := locked h hl hz (b+1) i
    have := hb xs
    omega
  intro w c hw he i
  have hb := he.1
  clear he
  induction hw with
  | copies => rfl
  | atom j => exact False.elim (neg j hb)
  | cat _ _ ih jh =>
    rw [expand_add,bounded_append] at hb
    rw [plus,Nat.add_mod,ih hb.1,jh hb.2]

end ClockSpectra.DoubleLump
