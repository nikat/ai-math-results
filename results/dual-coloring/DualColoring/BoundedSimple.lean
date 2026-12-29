import DualColoring.BoundedWalk

/-!
# Word-machine simulation of non-looping instructions

A subprogram preserves every cell below the current allocation pointer.
This keeps saved operands and the original environment available across
the evaluation of the remaining operands. The final arithmetic step
then uses the finite-word evaluation theorem.
-/
namespace DualColoring.Uniform.Bounded.VM
open Machine (Val Op put)
open Heap

variable {w : Nat} {b : Bool} {n k : Word w}

theorem sim_arg (n k : Word w) {b : Bool} : Sim n k (.arg (b := b)) := by
  intro _ _ S x s rep fresh _ r
  exact ⟨S,x,step n k _,⟨.refl _,fresh,Nat.le_add_right _ _⟩,rep⟩

theorem sim_lit (n k : Word w) {b : Bool} (i : Nat) :
    Sim n k (.lit (b := b) i) := by
  intro fit _ S x s _ fresh _ r
  rw [Fits] at fit
  refine ⟨S,.num (Word.ofNat w i),step n k _,⟨.refl _,fresh,Nat.le_add_right _ _⟩,?_⟩
  have h : Heap.Rep S (.num (Word.ofNat w i)) (.num (Word.ofNat w i).val) := .num _
  rw [Word.ofNat_val_of_le _ _ (by omega)] at h
  exact h

theorem sim_bound (n k : Word w) {b : Bool} (d : Nat) :
    Sim n k (.bound (b := b) d) := by
  intro fit _ S x s _ fresh _ r
  rw [Fits] at fit
  rw [Code.rate]
  refine ⟨S,.num (Word.cap n d),(step n k _).mono (by omega),
    ⟨.refl _,fresh,Nat.le_add_right _ _⟩,?_⟩
  have h : Heap.Rep S (.num (Word.cap n d)) (.num (Word.cap n d).val) := .num _
  rw [Word.cap_val, Nat.min_eq_left (by omega)] at h
  exact h

theorem sim_up {x : Code false} (hx : Sim n k x) : Sim n k (.up x) := by
  intro fit hk S env s rep fresh room r
  rw [Code.rate] at room ⊢
  obtain ⟨T,y,walk,p,hr⟩ := hx fit hk rep fresh (by omega) r
  exact ⟨T,y,walk.before rfl,⟨p.toGrowth,p.fresh,by have := p.top_le; omega⟩,hr⟩

theorem sim_use {x : Code false} {f : Code b} (hx : Sim n k x) (hf : Sim n k f) :
    Sim n k (.use x f) := by
  intro fit hk S env s rep fresh room r
  rw [Fits] at fit
  rw [Code.rate] at room ⊢
  obtain ⟨T,y,wx,px,rx⟩ := hx fit.1 hk rep fresh (by omega) (.applyTo f :: r)
  have atT := px.top_le
  obtain ⟨U,z,wf,pf,rf⟩ := hf fit.2 hk rx px.fresh (by omega) r
  refine ⟨U,z,?_,⟨px.toGrowth.trans pf.toGrowth,pf.fresh,by have := pf.top_le; omega⟩,rf⟩
  exact (((step n k (.enter S (.use x f) env r)).trans wx.after).trans wf).mono (by omega)

theorem sim_save {x f : Code true} (hx : Sim n k x) (hf : Sim n k f) :
    Sim n k (.save x f) := by
  intro fit hk S env s rep fresh room r
  rw [Fits] at fit
  rw [Code.rate] at room ⊢
  obtain ⟨T,y,wx,px,rx⟩ := hx fit.1 hk rep fresh (by omega) (.saveIn f env :: r)
  have atT := px.top_le
  obtain ⟨alloc,rp⟩ := mkPair_spec (rep.weaken px.toGrowth.extends_) rx (by omega)
  have atPair := alloc.top_eq
  obtain ⟨U,z,wf,pf,rf⟩ := hf fit.2 hk rp (alloc.fresh px.fresh) (by omega) r
  refine ⟨U,z,?_,⟨(px.toGrowth.trans alloc.toGrowth).trans pf.toGrowth,
    pf.fresh,by have := pf.top_le; omega⟩,rf⟩
  exact (((step n k (.enter S (.save x f) env r)).trans wx.after).trans wf).mono (by omega)

theorem sim_calc (o : Op) {x y z : Code b}
    (hx : Sim n k x) (hy : Sim n k y) (hz : Sim n k z) : Sim n k (.calc o x y z) := by
  intro fit hk S env s rep fresh room r
  rw [Fits] at fit
  rw [Code.rate] at room ⊢
  obtain ⟨A,a,wx,px,rx⟩ := hx fit.1 hk rep fresh (by omega) (.first o y z env :: r)
  have atA := px.top_le
  have saved := rep.weaken px.toGrowth.extends_
  obtain ⟨B,b',wy,py,ry⟩ := hy fit.2.1 hk saved px.fresh (by omega) (.second o a z env :: r)
  have atB := py.top_le
  obtain ⟨C,c,wz,pz,rz⟩ := hz fit.2.2 hk (saved.weaken py.toGrowth.extends_) py.fresh
    (by omega) (.third o a b' :: r)
  have atC := pz.top_le
  have ac := py.toGrowth.trans pz.toGrowth
  obtain ⟨alloc,res⟩ := eval_spec (rx.weaken ac.extends_) (ry.weaken pz.toGrowth.extends_)
    rz o (by omega)
  refine ⟨_,_,?_,⟨(px.toGrowth.trans ac).trans alloc.toGrowth,alloc.fresh pz.fresh,?_⟩,res⟩
  · have init := step n k (.enter S (.calc o x y z) env r)
    exact (((init.trans wx.after).trans wy.after).trans wz.after).mono (by omega)
  · have := alloc.top_eq
    have : slots o ≤ 2 := by cases o <;> decide
    omega

end DualColoring.Uniform.Bounded.VM
