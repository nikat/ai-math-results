import ClockSpectra.EqualLumpBad
import ClockSpectra.DoubleLumpSplit

/-! On the first simultaneous split, the common excess makes the
translation score independent of the order of the two source blocks. -/
namespace ClockSpectra.EqualLump
open Profile (Rules)
open DoubleLump Same PeriodTable
variable {P : Rules} {f : Frame} {s : Order} {a : Rows} {w : W} {c d : Vec}

def total (v : Vec) := v false + v true
def preserve : Law := fun c a _ => total a = total c

theorem split_child (hf : Valid P f) (hs : ∀ i, Separated P f i (s i))
    (hw : Form f w c) (x : Bool) :
    ∃ d, Form f (child P x w) d ∧ total d = total c := by
  have hl : DoubleLump.Linear preserve := by
    refine ⟨rfl,?_⟩
    intro c d p q a b hp ha
    unfold preserve total at *
    unfold plus;omega
  have hr : RealizesLaw P f f preserve := by
    have hu (i) : total (unit i) = 1 := by cases i <;> rfl
    intro i x
    obtain ⟨z,l,u,r,v,e,g⟩ := hs i
    rcases (by decide : ∀ i t : Bool, t = i ∨ t = (!i)) z x with rfl|rfl
    · rw [e,g]
      exact ⟨_,_,(Form.atom _).pad _ _,(Form.atom _).pad _ _,(hu _).trans (hu _).symm⟩
    · rw [Bool.not_not,g,e]
      exact ⟨_,_,(Form.atom _).pad _ _,(Form.atom _).pad _ _,(hu _).trans (hu _).symm⟩
  obtain ⟨a,_,ha,_,he⟩ := hw.children hf.copy hr hl x
  exact ⟨_,ha,he⟩

theorem same_score (he : E P f false = E P f true) (h : total d = total c) (v : W) :
    score P f v (fun i => c (!i)) = score P f v d := by
  have e : c true + c false = d false + d true := by unfold total at h;omega
  let n := E P f true + 2*E P f true
  have hn : 2*E P f true + E P f true = n := by unfold n;omega
  have t := congrArg (fun k => n*k) e
  simp only [Nat.mul_add] at t
  simp only [score,he,hn,Bool.not_false,Bool.not_true]
  unfold n at *
  omega

theorem action_split (hf : Valid P f) (hs : ∀ i, Separated P f i (s i))
    (heq : E P f false = E P f true)
    (hw : Form f w c) : op P true (expand P w) = T3 (score P f w c) := by
  funext p j
  induction j generalizing p w c with
  | zero | succ j ih =>
    obtain ⟨x,q,rfl⟩ : ∃ x q, p=prepend x q := by
      refine ⟨p 0,shift p,?_⟩; funext j; cases j <;> rfl
    have he := score_eq hf hw x
    have hd : digit (score P f w c)=root P w := by
      apply Bool.eq_iff_iff.mpr
      unfold digit
      cases x <;> cases hr : root P w <;> simp [hr] at he ⊢ <;> omega
    rw [op_step,sweep_stripe,T3_step,hd]
    first
    | rfl
    | obtain ⟨d,hf',htt⟩ := split_child hf hs hw (true ^^ x)
      rw [same_score heq htt] at he
      rw [show (score P f w c + 3*x.toNat-3*(x ^^ root P w).toNat)/2 =
          score P f (child P (true ^^ x) w) d by omega]
      exact ih hf' q

theorem split_good (hf : Valid P f) (hs : ∀ i, Separated P f i (s i))
    (heq : E P f false = E P f true) : Good P f := by
  have hx (i x) : ∃ j l u, child P x (f i) = pad l (f j) u := by
    obtain ⟨z,l,u,r,v,e,g⟩ := hs i
    rcases (by decide : ∀ i t : Bool, t = i ∨ t = (!i)) z x with rfl|rfl
    · exact ⟨_,_,_,e⟩
    · exact ⟨_,_,_,g⟩
  intro i
  refine ⟨frame_bounded hf hx i,?_⟩
  rw [action_split hf hs heq (Form.atom i)]
  exact .unit _

end ClockSpectra.EqualLump
