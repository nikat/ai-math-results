import MSSC.PackProfileTask
import MSSC.ProfileRateCover

/-! The four-counter family for the actual integer designs. Its
enumeration cost uses the same A as all seven numerical prices. -/
namespace MSSC.Edition2.Profile.Sample
noncomputable section
open Covering
variable {D : Design} (s : Sample D)

def target := job D s.N s.i s.l s.j
def kind := letterType D s.N

theorem target_type : (s.target.all s.kind).Perm (Rows.form s.i s.j s.l) :=
  job_typed D s.N s.i s.l s.j s.sizes.1 s.sizes.2.1 s.sizes.2.2

theorem target_len : s.target.size s.kind = s.n := by
  rw [Rows.Task.size,s.target_type.length_eq,Rows.form_length,n]
  omega

theorem target_count : classCount (s.target.all s.kind) = s.pop := by
  rw [classCount_perm s.target_type,Rows.form_cost]
  rfl

theorem target_fee : s.target.fee s.kind = s.pre * s.suf * s.letter ^ s.b := by
  rw [Rows.Task.fees]
  simp only [target,kind,job,region,ordinary,frozen,letterType,Rows.form_fixed,Nat.mul_one]
  simp only [Rows.form_cost]
  rfl

def height (K : Nat) := Rows.height (Rows.scale K s.kind)

def menu {K : Nat} (large : s.height K ^ 2 ≤ s.n) :=
  Rows.deck s.target s.kind (Rows.scale K s.kind) (by unfold Rows.scale;omega)
    (s.target_len ▸ large)

theorem menu_bound {K : Nat} (pos : 0 < K) (large : s.height K ^ 2 ≤ s.n) :
    ((s.menu large).count:ℝ) ≤ ((s.n^s.height K * 2^(s.n/K) : ℕ) : ℝ)*s.A := by
  have h := Rows.order_bound s.target s.kind K pos (s.target_len ▸ large)
  change (s.menu large).family.orders.length*s.target.fee s.kind ≤
    (s.target.size s.kind^s.height K * 2^(s.target.size s.kind/K)) *
      classCount (s.target.all s.kind) at h
  rw [Rows.Deck.family_length,s.target_len,s.target_count,s.target_fee] at h
  have hp := s.pre_pos
  have hs := s.suf_pos
  have hl := s.letter_pos
  rw [A,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem menu_program {X : Type} {S : Scope X} {v : X → Sample D}
    {N K : Nat} (const : ∀ x, (v x).N = N)
    (i : Reads S (fun x => (v x).i)) (l : Reads S (fun x => (v x).l))
    (j : Reads S (fun x => (v x).j)) (small : Poly S.n (fun x => (v x).n))
    (large : ∀ x, (v x).height K ^ 2 ≤ (v x).n) :
    Rows.DeckRead S (fun x => (v x).menu (large x)) := by
  have job : Rows.TaskRead S (fun x => (v x).target) := by
    have eq (x : X) := (v x).target_len
    simp only [target,kind,const] at eq ⊢
    exact job_readable D N i l j small eq
  have letter : FiniteRead S (fun x => (v x).kind) := by
    simp only [kind,const]
    exact .const _ _
  have h : FiniteRead S (fun x => (v x).height K) :=
    letter.map (fun H => Rows.height (Rows.scale K H))
  refine ⟨job,letter,fun x => Profile.letter_pos D (v x).hd _ (v x).hN,
    h,(job.size letter.vector).div (h.select id),?_,
    letter.select (fun H => Rows.scale K H ^ 4)⟩
  exact (job.poly letter.vector).le fun _ => Nat.div_le_self ..

theorem menu_complete {K : Nat} (large : s.height K ^ 2 ≤ s.n)
    (v : Rows.Word) (t : v.Perm (Rows.form s.i s.j s.l)) :
    ∃ i < (s.menu large).count, Arranged (s.target.shape s.kind)
      (readOrder ((s.menu large).select i) v) :=
  (s.menu large).select_covers v (t.trans s.target_type.symm)

theorem menu_valid {K : Nat} (large : s.height K ^ 2 ≤ s.n) (i : Nat) :
    (List.range s.n).Perm ((s.menu large).select i) := by
  have p := (s.menu large).select_valid i
  have len : (s.menu large).n = s.n := s.target_len
  rwa [len] at p

end
end MSSC.Edition2.Profile.Sample
