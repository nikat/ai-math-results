import ClockSpectra.DoubleLumpTransfer

/-! At the first simultaneous split the physical action of each frame
product is exactly translation by its signed score divided by three. -/
namespace ClockSpectra.DoubleLump
open Profile PeriodTable Same
variable {P : Rules} {f : Frame} {c : Vec} {w : W}

def swap : Law := fun c a _ => ∀ i, a i=c (!i)

theorem split_child (hf : Valid P f) (hs : ∀ i, Split P f i)
    (hw : Form f w c) (x : Bool) : Form f (child P x w) (fun i => c (!i)) := by
  have hl : Linear swap := by
    refine ⟨fun _ => rfl,?_⟩
    intro c d p q a b hp ha i
    simp only [plus,hp i,ha i]
  have hr : RealizesLaw P f f swap := by
    intro i x
    obtain ⟨l,u,ha⟩ := hs i x
    obtain ⟨l',u',hb⟩ := hs i (!x)
    rw [ha,hb]
    exact ⟨_,_,(Form.atom _).pad _ _,(Form.atom _).pad _ _,
      fun j => by cases i <;> cases j <;> rfl⟩
  obtain ⟨a,_,ha,_,he⟩ := hw.children hf.copy hr hl x
  rw [←show a=(fun i => c (!i)) from funext he]
  exact ha

def score (P : Rules) (f : Frame) (w : W) (c : Vec) : Int :=
  3*(w.length:Int) - (((E P f false+2*E P f true)*c false):Nat) -
    (((2*E P f false+E P f true)*c true):Nat)

theorem score_eq (hf : Valid P f) (hw : Form f w c) (x : Bool) :
    2*score P f (child P (true ^^ x) w) (fun i => c (!i)) =
    score P f w c + 3*x.toNat-3*(x ^^ root P w).toNat := by
  have hx := child_size P w (true ^^ x)
  rw [hw.expand_len hf false] at hx
  simp only [score,Bool.not_true,Bool.not_false,Nat.add_mul,Nat.mul_assoc,
    Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int]
  cases x <;> cases h : root P w <;> simp [h] at hx ⊢ <;> omega

theorem action_split (hf : Valid P f) (hs : ∀ i, Split P f i)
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
    | rw [show (score P f w c + 3*x.toNat-3*(x ^^ root P w).toNat)/2=score P f (child P (true ^^ x) w)
            (fun i => c (!i)) by omega]
      exact ih (split_child hf hs hw _) q

theorem split_good (hf : Valid P f) (hs : ∀ i, Split P f i) : Good P f := by
  intro i
  refine ⟨frame_bounded hf (fun j x => ⟨!j,hs j x⟩) i,?_⟩
  rw [action_split hf hs (Form.atom i)]
  exact .unit _

end ClockSpectra.DoubleLump
