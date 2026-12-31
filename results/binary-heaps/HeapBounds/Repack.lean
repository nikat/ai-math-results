import HeapBounds.FiniteOpt

/-! A deterministic way to repack realized heaps. The comparisons below
are valid even when the perfect pieces have dependent histories. -/

namespace HeapBounds.Repack
open HeapBounds.Tree

def fee (j : ℕ) := 2 * (j+1)
def overhead (h : ℕ) := (h+1)*(h+2)
def cutCost (h n : ℕ) := overhead h + if n+1 = 2^(h+1) then 2 else 0
def width (f : Multiset Tree) := (f.map fun t => 2^t.ht : Multiset ℕ).sum
def allowance (f : Multiset Tree) := (f.map fun t => fee t.ht).sum
def lab (t : Tree) : Multiset ℕ := t.keys
def labels (f : Multiset Tree) : Multiset ℕ := (f.map lab).sum

def Ready (f : Multiset Tree) (v : ℕ → ℕ) : Prop :=
  ∀ t ∈ f, Perfect t.ht t ∧ t.Heap v

@[simp] theorem width_cons (t : Tree) (f : Multiset Tree) :
    width (t ::ₘ f) = 2^t.ht + width f := by simp [width]
@[simp] theorem allowance_cons (t : Tree) (f : Multiset Tree) :
    allowance (t ::ₘ f) = fee t.ht + allowance f := by simp [allowance]
@[simp] theorem labels_cons (t : Tree) (f : Multiset Tree) :
    labels (t ::ₘ f) = lab t + labels f := by simp [labels]
@[simp] theorem lab_node (x : ℕ) (l r : Tree) :
    lab (node x l r) = {x} + (lab l + lab r) := by
  simp [lab, keys]

theorem perfect_shape {j : ℕ} {s t : Tree} (p : Perfect j s) (e : t.shape = s.shape) :
    Perfect j t := by
  induction p generalizing t with
  | zero =>
    cases t <;> simp [shape] at e
    exact .zero
  | step _ _ il ir =>
    cases t <;> simp [shape] at e
    exact .step (il e.1) (ir e.2)

theorem complete_shape {j : ℕ} {s t : Tree} (p : Complete j s) (e : t.shape = s.shape) :
    Complete j t := by
  induction p generalizing t with
  | zero =>
    cases t <;> simp [shape] at e
    exact .zero
  | tip =>
    have a : Perfect 1 t := perfect_shape (.step .zero .zero) e
    cases a with
    | step l r => cases l; cases r; exact .tip
  | left _ r il =>
    cases t <;> simp [shape] at e
    exact .left (il e.1) (perfect_shape r e.2)
  | right l _ ir =>
    cases t <;> simp [shape] at e
    exact .right (perfect_shape l e.1) (ir e.2)

/-- A dyadic sum which is a power of two has an even number of
smallest summands unless there is just one summand. -/
theorem pair {k : ℕ} {f : Multiset Tree} (w : width f = 2^k) (n : 2 ≤ f.card) :
    ∃ a b g, f = a ::ₘ b ::ₘ g ∧ a.ht = b.ht := by
  obtain ⟨a,ha,hmin⟩ := Multiset.exists_min_image Tree.ht
    (Multiset.card_pos.mp (show 0 < f.card by omega))
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [width_cons] at w
  rw [Multiset.card_cons] at n
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero
    (Multiset.card_pos.mp (show 0 < r.card by omega))
  have hpos : 0 < width r := by
    obtain ⟨g,hg⟩ := Multiset.exists_cons_of_mem hb
    rw [hg,width_cons]
    positivity
  have lt : a.ht < k :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  by_cases e : ∃ b ∈ r, a.ht = b.ht
  · obtain ⟨b,hb,eq⟩ := e
    obtain ⟨g,hg⟩ := Multiset.exists_cons_of_mem hb
    exact ⟨a,b,g,by rw [hg],eq⟩
  have dv : 2^(a.ht+1) ∣ width r := by
    apply Multiset.dvd_sum
    intro j hj
    obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hj
    have le := hmin t (Multiset.mem_cons_of_mem ht)
    exact Nat.pow_dvd_pow 2 (lt_of_le_of_ne le fun h => e ⟨t,ht,h⟩)
  have d := Nat.dvd_sub (Nat.pow_dvd_pow 2 lt) dv
  rw [← w,Nat.add_sub_cancel,pow_succ] at d
  have := Nat.two_pow_pos a.ht
  exact (Nat.not_dvd_of_pos_of_lt this (by omega) d).elim

/-- The same list of available labels is used for every comparison in
the forest. The last inequality carries the final root allowance. -/
def Delivers (k : ℕ) (u : List ℕ) (p : Prog) (v : ℕ → ℕ) (budget : ℕ) : Prop :=
  Perfect k (p.run v) ∧ (p.run v).Heap v ∧ (p.run v).keys.Perm u ∧
  p.Uses v u ∧ p.cost v + fee k ≤ budget

theorem regroup (k : ℕ) (u : List ℕ) (f : Multiset Tree) (l : Multiset ℕ)
    (w : width f = 2^k) (n : l.card + 1 = f.card) :
    ∃ p, ∀ v, Ready f v → labels f + l = (u : Multiset ℕ) →
      Delivers k u p v (allowance f) := by
  by_cases lo : f.card < 2
  · have nz := Multiset.card_pos.mp (show 0 < f.card by omega)
    obtain ⟨t,ht⟩ := Multiset.exists_mem_of_ne_zero nz
    obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ht
    rw [Multiset.card_cons] at lo n
    have hr := Multiset.card_eq_zero.mp (show r.card = 0 by omega)
    have hl := Multiset.card_eq_zero.mp (show l.card = 0 by omega)
    subst r l
    simp [width] at w
    subst k
    refine ⟨.pure t,fun v ready e => ?_⟩
    obtain ⟨pt,th⟩ := ready t (by simp)
    exact ⟨pt,th,Multiset.coe_eq_coe.mp (by simpa [labels,lab,Prog.run] using e),
      trivial,by simp [Prog.cost,allowance]⟩
  obtain ⟨a,b,g,rfl,eq⟩ := pair w (by omega)
  have nz := Multiset.card_pos.mp (show 0 < l.card by omega)
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero nz
  obtain ⟨l',rfl⟩ := Multiset.exists_cons_of_mem hx
  have more (t : Tree) : ∃ p, t.ht = a.ht+1 → ∀ v, Ready (t ::ₘ g) v →
      labels (t ::ₘ g) + l' = (u : Multiset ℕ) →
      Delivers k u p v (allowance (t ::ₘ g)) := by
    by_cases et : t.ht = a.ht+1
    · have w' : width (t ::ₘ g) = 2^k := by
        simp only [width_cons,et,eq,pow_succ] at w ⊢
        omega
      have n' : l'.card + 1 = (t ::ₘ g).card := by
        simp only [Multiset.card_cons] at n ⊢
        omega
      obtain ⟨p,hp⟩ := regroup k u (t ::ₘ g) l' w' n'
      exact ⟨p,fun _ => hp⟩
    · exact ⟨.pure nil,fun e => (et e).elim⟩
  choose next hnext using more
  refine ⟨(merge x a b).bind next,fun v ready e => ?_⟩
  obtain ⟨pa,ha⟩ := ready a (by simp)
  obtain ⟨pb,hb⟩ := ready b (by simp)
  obtain ⟨hs,hp,hh,_⟩ := merge_spec x a b v ha hb
  rw [← eq] at pb
  have hc := merge_cost x a b v
  have valid := perfect_shape (Perfect.step pa pb) hs
  have ln : lab ((merge x a b).run v) = {x} + (lab a + lab b) :=
    (Multiset.coe_eq_coe.mpr hp).trans (lab_node _ _ _)
  have eu : ({x} : Multiset ℕ) + (lab a + lab b) + labels g + l' = ↑u := by
    rw [← e,labels_cons,labels_cons]
    simp [add_comm,add_assoc]
  have used : (merge x a b).Uses v u := by
    apply merge_uses_aux
    · rw [← Multiset.mem_coe,← eu]; simp
    · intro i hi
      rw [← Multiset.mem_coe,← eu]; simp [lab,hi]
    · intro i hi
      rw [← Multiset.mem_coe,← eu]; simp [lab,hi]
  have hrec := hnext _ valid.height v (by
    intro t ht
    rcases Multiset.mem_cons.mp ht with rfl|ht
    · rw [valid.height]; exact ⟨valid,hh⟩
    · exact ready t (by simp [ht])) (by rw [labels_cons,ln]; exact eu)
  unfold Delivers at hrec ⊢
  simp only [Prog.run_bind,Prog.cost_bind]
  refine ⟨hrec.1,hrec.2.1,hrec.2.2.1,
    Prog.uses_bind _ _ _ _ used hrec.2.2.2.1,?_⟩
  have c := hrec.2.2.2.2
  simp only [allowance_cons,valid.height,eq,max_self,fee] at c hc ⊢
  omega
termination_by f.card
decreasing_by subst f; simp

theorem overhead_step (h : ℕ) : overhead (h+1) = overhead h + fee (h+1) := by
  unfold overhead fee
  ring

theorem cutCost_le (h n : ℕ) : cutCost h n ≤ overhead h + 2 := by
  unfold cutCost; split <;> omega

def Cut (t : Tree) (B : ℕ) : Prop :=
  ∃ (f : Multiset Tree) (l : Multiset ℕ), width f = t.keys.length+1 ∧
    allowance f ≤ B ∧ l.card+1 = f.card ∧ labels f + l = lab t ∧
    ∀ v, t.Heap v → Ready f v

theorem single {j : ℕ} {t : Tree} (c : Perfect j t) :
    Cut t (fee j) := by
  refine ⟨t ::ₘ 0,0,?_,?_,by simp,by simp [labels],?_⟩
  · simp [width,c.height,c.count]
  · simp [allowance,c.height]
  · intro v hv u hu
    simp at hu
    subst u
    rw [c.height]
    exact ⟨c,hv⟩

/-- Cut along the possibly incomplete side. Each retained child is
perfect, and each discarded root becomes a free label. -/
theorem split {h : ℕ} {t : Tree} (c : Complete h t) :
    Cut t (cutCost h t.keys.length) := by
  induction c with
  | zero => exact single .zero
  | tip => exact single (.step .zero .zero)
  | @left h x l r _ p ih =>
    obtain ⟨f,s,w,b,a,e,hf⟩ := ih
    refine ⟨r ::ₘ f,x ::ₘ s,?_,?_,by simp [a],?_,?_⟩
    · rw [width_cons,p.height,w,← p.count]
      simp only [keys,List.length_cons,List.length_append]
      omega
    · have bound := b.trans (cutCost_le _ _)
      rw [allowance_cons,p.height,cutCost,overhead_step]
      unfold fee
      omega
    · rw [labels_cons,lab_node,← e]
      simp [add_comm,add_left_comm]
    · intro v hv t ht
      rcases Multiset.mem_cons.mp ht with rfl | ht
      · rw [p.height]; exact ⟨p,hv.2.1⟩
      · exact hf v hv.1 t ht
  | @right h x l r p _ ih =>
    obtain ⟨f,s,w,b,a,e,hf⟩ := ih
    refine ⟨l ::ₘ f,x ::ₘ s,?_,?_,by simp [a],?_,?_⟩
    · rw [width_cons,p.height,w,← p.count]
      simp only [keys,List.length_cons,List.length_append]
      omega
    · have full : (node x l r).keys.length+1 = 2^(h+1+1) ↔
          r.keys.length+1 = 2^(h+1) := by
        rw [keys,List.length_cons,List.length_append,pow_succ _ (h+1)]
        have := p.count
        omega
      simp only [allowance_cons,p.height,cutCost,overhead_step,full]
      unfold cutCost at b
      omega
    · rw [labels_cons,lab_node,← e]
      simp [add_comm,add_left_comm]
    · intro v hv t ht
      rcases Multiset.mem_cons.mp ht with rfl | ht
      · rw [p.height]; exact ⟨p,hv.1⟩
      · exact hf v hv.2.1 t ht

@[simp] theorem width_add (f g : Multiset Tree) : width (f+g) = width f + width g := by
  simp [width]
@[simp] theorem allowance_add (f g : Multiset Tree) :
    allowance (f+g) = allowance f + allowance g := by simp [allowance]
@[simp] theorem labels_add (f g : Multiset Tree) :
    labels (f+g) = labels f + labels g := by simp [labels]

theorem Ready.add {f g : Multiset Tree} {v : ℕ → ℕ} (a : Ready f v) (b : Ready g v) :
    Ready (f+g) v := by
  intro t ht
  exact (Multiset.mem_add.mp ht).elim (a t) (b t)

end HeapBounds.Repack
