import ClockSpectra.EqualLumpMark
import ClockSpectra.DoubleLumpTransfer

/-! The two negative endpoints are infinite concentration and mixed stripes. -/
namespace ClockSpectra.EqualLump
open Profile (Rules)
open DoubleLump
variable {P : Rules} {f : Frame} {s : Order} {a : Rows} {i : Bool}

theorem lift_down (t : Together P f s a) : Lift P f (down f s a) :=
  fun i => ⟨_,_,_,_,(t i).onRow,(t i).offRow⟩

theorem unbounded_step (h : Valid P f) (t : Together P f s a) (hz : size P f s a = 0)
    (i : Bool) (B : Nat) (hb : ∀ xs, (run P (expand P (f i)) xs).length ≤ B)
    (n : Nat) : H P f i + n ≤ B := by
  induction n generalizing f a with
  | zero => exact hb []
  | succ n ih =>
    have hc (xs) : (run P (expand P (child P (a i).z (f i))) xs).length ≤ B := by
      rw [child,expand,←sweep_stripe]
      exact hb ((a i).z::xs)
    have he : child P (a i).z (f i) = pad (a i).l (down f s a i) (a i).u := (t i).onRow
    simp only [he,pad,expand_add,run_append,List.length_append] at hc
    have ha := all_of_zero h s a hz
    have hz' := shrink h t ha
    have hb' (ys) : (run P (expand P (down f s a i)) ys).length ≤ B := by
      obtain ⟨xs,rfl⟩ := feed_surjective P (expand P (C (a i).l)) ys
      specialize hc xs
      omega
    have hn := ih (valid_down h s a) (fun j => descend_row h t j (ha j)) (by omega) hb'
    rw [down_H h.copy] at hn
    have h0 := h.positive false
    have h1 := h.positive true
    cases e : s i <;> rw [e] at hn <;> cases i <;> simp at hn <;> omega

theorem atom_bound {w c} (hw : Form f w c) (hi : c i ≠ 0)
    (hb : Bounded P (expand P w)) : Bounded P (expand P (f i)) := by
  induction hw with
  | copies n => exact False.elim (hi rfl)
  | atom j =>
    have he : i = j := by
      apply Classical.byContradiction;intro h;simp [unit,h] at hi
    exact he.symm ▸ hb
  | @cat u v c d _ _ ih jh =>
    rw [expand_add,bounded_append] at hb
    unfold plus at hi
    by_cases e : c i = 0
    · exact jh (by omega) hb.2
    · exact ih e hb.1

theorem forever_bad (h : Valid P f) (t : Together P f s a) (hz : size P f s a = 0) :
    Bad P f := by
  intro w c hw he i
  by_cases e : c i = 0
  · simp [e]
  obtain ⟨B,hb⟩ := atom_bound hw e he.1
  have := unbounded_step h t hz i B hb (B+1)
  omega

def counts (i : Bool) : Law := fun c a b =>
  (∀ j, a j + b j = c i + c (!i)) ∧
  (a i + a (!i))%2 = c i%2 ∧ (b i + b (!i))%2 = c i%2

theorem counts_linear (i) : DoubleLump.Linear (counts i) := by
  refine ⟨⟨fun _ => rfl,rfl,rfl⟩,?_⟩
  rintro c d x y z t ⟨hx,hx₁,hx₂⟩ ⟨hz,hz₁,hz₂⟩
  unfold counts plus
  exact ⟨fun j => by have := hx j;have := hz j;omega,by omega,by omega⟩

theorem counts_rows {j k r} (hs : Separated P f i j) (hl : Active P f (!i) k r) :
    RealizesLaw P f f (counts i) := by
  have c1 (i j : Bool) : counts i (unit i) (unit j) (unit (!j)) := by
    unfold counts; cases i <;> cases j <;> decide
  have c2 (i j : Bool) : counts i (unit (!i)) (plus (plus (unit j) nothing) (unit (!j))) nothing := by
    unfold counts; cases i <;> cases j <;> decide
  have symm {c a b} (h : counts i c a b) : counts i c b a :=
    ⟨fun j => (Nat.add_comm ..).trans (h.1 j),h.2.2,h.2.1⟩
  intro t x
  rcases (by decide : ∀ i t : Bool, t = i ∨ t = (!i)) i t with rfl|rfl
  · obtain ⟨z,l,u,r,v,e,g⟩ := hs
    rcases (by decide : ∀ i t : Bool, t = i ∨ t = (!i)) z x with rfl|rfl
    · rw [e,g]
      exact ⟨_,_,(Form.atom _).pad _ _,(Form.atom _).pad _ _,c1 ..⟩
    · rw [Bool.not_not,g,e]
      exact ⟨_,_,(Form.atom _).pad _ _,(Form.atom _).pad _ _,symm (c1 ..)⟩
  · have hf : Form f (pack f k r.m) (plus (plus (unit k) nothing) (unit (!k))) :=
      ((Form.atom _).cat (Form.copies _)).cat (Form.atom _)
    rcases (by decide : ∀ i t : Bool, t = i ∨ t = (!i)) r.z x with rfl|rfl
    · rw [hl.onRow,hl.offRow]
      exact ⟨_,_,hf.pad _ _,Form.copies _,c2 ..⟩
    · rw [Bool.not_not,hl.offRow,hl.onRow]
      exact ⟨_,_,Form.copies _,hf.pad _ _,symm (c2 ..)⟩

def ids (P : Rules) (f : Frame) (i : Bool) : Trace.Family :=
  fun k l m => ∃ w c, Form f w c ∧ Realizes P (expand P w) zero ∧
    c i = k ∧ c (!i) = l ∧ w.length = m

theorem mixed_bad {j k r} (h : Valid P f) (hs : Separated P f i j) (hl : Active P f (!i) k r) :
    Bad P f := by
  have steps : Trace.EqualSteps (ids P f i) (E P f i) (E P f (!i)) := by
    rintro _ _ _ ⟨w,c,hw,he,rfl,rfl,rfl⟩
    obtain ⟨a,b,ha,hb,hc,ha',hb'⟩ := hw.children h.copy (counts_rows hs hl) (counts_linear i) false
    have hp : parity (expand P w) = false := he.2 []
    have hlen := stripe_lengths (expand P w)
    simp [parity] at hp
    have e := hw.expand_len h i
    refine ⟨_,_,_,_,_,⟨_,_,ha,step he,rfl,rfl,rfl⟩,
      ⟨_,_,hb,step he,rfl,rfl,?_⟩,hc i,hc (!i),?_,ha',hb'⟩ <;>
      simp only [child,Bool.not_false] <;> omega
  intro w c hw he j
  have pos := h.epos i
  have hm : ids P f i (c i) (c (!i)) w.length := ⟨_,_,hw,he,rfl,rfl,rfl⟩
  have hh := Trace.Mixed.force (Trace.Mixed.equalLaw steps) (by omega) (by simp) _ _ _ hm
  rcases (by decide : ∀ i j : Bool, j = i ∨ j = (!i)) i j with rfl|rfl
  · exact hh.1
  · exact hh.2
end ClockSpectra.EqualLump
