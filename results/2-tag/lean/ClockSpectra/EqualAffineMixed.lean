import ClockSpectra.EqualAffineLifts

/-! Mixed products vanish on the orbit of twice the basic vector.
A product kills every translate of both paired vectors. Its vanishing
therefore propagates along every generator of the orbit. -/
namespace ClockSpectra.EqualAffine.Relation
open Lean.Grind
variable {P : Rules} {d : Inverse P} {a b : Q d}

theorem mixed_inv (a : Q d) (v : Vect d) :
    changeQ (inv a) v = -applyQ (inv a) (changeQ a v) := by
  rw [changeQ,changeQ,apply_sub,apply_cancel'];grind

theorem p_seed (d : Inverse P) : changeQ (r d*r d) (seed d) = z d := rfl
theorem q_seed_twice (d : Inverse P) : changeQ (s d*s d) (seed d) = -z d := by
  have ht := (mirror_sq (a:=1) (b:=1) (d:=d) (fun _ => by simp)).change (seed d)
  rw [conj_one,conj_one,apply_Hseed,mixed_inv,p_seed,apply_z,apply_neg,apply_z] at ht
  exact ht

theorem move_change (a b : Q d) (v : Vect d) :
    changeQ a (applyQ b v) = applyQ b (changeQ (conj (inv b) a) v) := by
  rw [apply_change,act_inv]

theorem pair_vanish (ha : Reach d a) (hb : Reach d b) {u : Q d} (hu : Reach d u) :
    let g := conj a (r d*r d)
    let t := conj b (s d*s d)
    let x := applyQ u (e d + applyQ (r d) (e d))
    let y := applyQ u (e d + applyQ (s d) (e d))
    (changeQ g (changeQ t x) = 0 ∧ changeQ g (changeQ t y) = 0) ∧
    (changeQ t (changeQ g x) = 0 ∧ changeQ t (changeQ g y) = 0) := by
  dsimp only
  have defn (g : Q d) (x : Vect d) : changeQ g x = applyQ g x-x := rfl
  have hg := ha.conjugate (.mul .r .r)
  have ht := hb.conjugate (.mul .s .s)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [defn (conj b _),change_sub,p_any ha hu,move_change,← conj_cat,
      p_any (.mul (.inv ht) ha) hu,apply_z]
    grind
  · rw [q_any hb hu,change_neg,change_z];grind
  · rw [p_any ha hu,change_z]
  · rw [defn (conj a _),change_sub,q_any hb hu,move_change,← conj_cat,
      q_any (.mul (.inv hg) hb) hu,apply_neg,apply_z]
    grind

def Kills (a b : Q d) (u : Q d) :=
  changeQ a (changeQ b (applyQ u (seed d))) = 0

theorem propagate {u : Q d} (hu : Reach d u)
    (he : ∀ v, Reach d v → ∀ g, g = r d ∨ g = s d →
      changeQ a (changeQ b (applyQ v (e d + applyQ g (e d)))) = 0)
    {v : Q d} (hv : Reach d v) :
    Kills a b (v*u) ↔ Kills a b v := by
  induction hu generalizing v with
  | one => rw [one_right]
  | mul hu _ ih jh =>
    rw [← m_assoc,jh (hv.mul hu),ih hv]
  | inv hu ih =>
    have ht := ih (hv.mul hu.inv)
    rw [m_assoc,cancel_left,one_right] at ht
    exact ht.symm
  | r | s =>
    have h (g : Q d) (hg : g = r d ∨ g = s d) : Kills a b (v*g) ↔ Kills a b v := by
      have ht := he v hv g hg
      rw [apply_add,change_add,change_add] at ht
      simp only [Kills,seed,apply_mul,apply_add,change_add]
      grind
    first | exact h _ (.inl rfl) | exact h _ (.inr rfl)

theorem kill_all {u : Q d} (hu : Reach d u) (h₀ : Kills a b u)
    (he : ∀ v, Reach d v → ∀ g, g = r d ∨ g = s d →
      changeQ a (changeQ b (applyQ v (e d + applyQ g (e d)))) = 0)
    {w : Vect d} (hw : M0 d w) : changeQ a (changeQ b w) = 0 := by
  have hz (v : Q d) (hv : Reach d v) : Kills a b v ↔ Kills a b 1 := by
    simpa only [one_left] using propagate hv he .one
  induction hw with
  | zero => simp
  | add _ _ ih jh => rw [change_add,change_add,ih,jh];grind
  | neg _ ih => rw [change_neg,change_neg,ih];grind
  | basic v hv => exact (hz v hv).mpr ((hz u hu).mp h₀)

theorem mixed (ha : Reach d a) (hb : Reach d b) {v : Vect d} (hv : M0 d v) :
    changeQ (conj a (r d*r d)) (changeQ (conj b (s d*s d)) v)=0 ∧
    changeQ (conj b (s d*s d)) (changeQ (conj a (r d*r d)) v)=0 := by
  constructor
  · apply kill_all hb _ _ hv
    · rw [Kills,change_conj b,apply_cancel',q_seed_twice,apply_neg,apply_z,change_neg,change_z]
      grind
    · rintro u hu g (rfl|rfl)
      · exact (pair_vanish ha hb hu).1.1
      · exact (pair_vanish ha hb hu).1.2
  · apply kill_all ha _ _ hv
    · rw [Kills,change_conj a,apply_cancel',p_seed,apply_z,change_z]
    · rintro u hu g (rfl|rfl)
      · exact (pair_vanish ha hb hu).2.1
      · exact (pair_vanish ha hb hu).2.2

end ClockSpectra.EqualAffine.Relation
