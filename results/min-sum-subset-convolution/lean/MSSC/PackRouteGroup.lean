import MSSC.PackRouteTile

/-! Partition columns by key, then cut each class into fixed-width
chunks. Empty and short classes require no balancing assumption. -/
namespace MSSC.Pack.Route
variable {X Y Z : Type} {r h c f n b : Nat} {S : X → Y → Z → Int}

theorem accum_filter (l : List X) (p : X → Bool) (f : X → Int) :
    accum (l.filter p) f + accum (l.filter (fun i => !p i)) f = accum l f := by
  induction l with
  | nil => simp
  | cons i l ih =>
    cases e : p i <;> simp only [List.filter_cons,e,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_false,ite_true,accum_cons] <;> omega

theorem filter_lengths (l : List X) (p : X → Bool) :
    (l.filter p).length + (l.filter (fun i => !p i)).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => cases e : p i <;> simp [e] <;> omega

variable (R : Route S r h c f)

theorem chunk (g : Integral (rectangle r b h) n) (pos : 0 < b)
    (key : R.Key) (l : List R.Col) (same : ∀ i ∈ l, R.key i = key) :
    ∃ a, a*b ≤ l.length+b ∧ Integral (R.within l) (a*n) := by
  suffices ∀ m, l.length ≤ m → ∃ a, a*b ≤ l.length+b ∧ Integral (R.within l) (a*n) from
    this _ (Nat.le_refl _)
  intro m
  induction m generalizing l with
  | zero =>
    intro le
    refine ⟨1,by omega,?_⟩
    rw [Nat.one_mul]
    exact R.tile l key same (g.select (rectangle_pad (Nat.le_refl _) (by omega) (Nat.le_refl _)))
  | succ m ih =>
    intro le
    by_cases short : l.length ≤ b
    · refine ⟨1,by omega,?_⟩
      rw [Nat.one_mul]
      exact R.tile l key same (g.select (rectangle_pad (Nat.le_refl _) short (Nat.le_refl _)))
    have u := R.tile (l.take b) key (fun i hi => same i (List.mem_of_mem_take hi))
      (g.select (rectangle_pad (Nat.le_refl _) (by simp; omega) (Nat.le_refl _)))
    obtain ⟨a,ha,rest⟩ := ih (l.drop b) (fun i hi => same i (List.mem_of_mem_drop hi))
      (by rw [List.length_drop]; omega)
    rw [List.length_drop] at ha
    refine ⟨1+a,by rw [Nat.add_mul,Nat.one_mul]; omega,?_⟩
    have e : R.within l = fun x y z => R.within (l.take b) x y z + R.within (l.drop b) x y z := by
      funext x y z
      simp only [within,← accum_append,List.take_append_drop]
    rw [e,Nat.add_mul,Nat.one_mul]
    exact u.add rest

theorem groups (g : Integral (rectangle r b h) n) (pos : 0 < b)
    (keys : List R.Key) (l : List R.Col) (cover : ∀ i ∈ l, R.key i ∈ keys) :
    ∃ a, a*b ≤ l.length+keys.length*b ∧ Integral (R.within l) (a*n) := by
  classical
  induction keys generalizing l with
  | nil =>
    have nil : l=[] := List.eq_nil_iff_forall_not_mem.mpr fun i hi => List.not_mem_nil (cover i hi)
    subst l
    exact ⟨0,by simp,by rw [Nat.zero_mul]; exact Integral.zero⟩
  | cons key keys ih =>
    let p := fun i => decide (R.key i = key)
    let u := l.filter p
    let v := l.filter (fun i => !p i)
    obtain ⟨a,ha,first⟩ := R.chunk g pos key u (fun i hi => of_decide_eq_true
      (List.mem_filter.mp hi).2)
    obtain ⟨d,hd,rest⟩ := ih v (by
      intro i hi
      obtain ⟨hi,hp⟩ := List.mem_filter.mp hi
      exact (List.mem_cons.mp (cover i hi)).resolve_left (by simpa [p] using hp))
    have len : u.length + v.length = l.length := by
      exact filter_lengths l p
    refine ⟨a+d,by rw [Nat.add_mul,List.length_cons,Nat.succ_mul]; omega,?_⟩
    have e : R.within l = fun x y z => R.within u x y z + R.within v x y z :=
      funext fun x => funext fun y => funext fun z => (accum_filter l p (R.term x y z)).symm
    rw [e,Nat.add_mul]
    exact first.add rest

include R
theorem cost (g : Integral (rectangle r b h) n) (pos : 0 < b) (capacity : c ≤ f*b) :
    Integral S (2*f*n) := by
  obtain ⟨a,ha,plan⟩ := R.groups g pos R.keys R.cols R.coverage
  have le : a ≤ 2*f := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.two_mul,Nat.add_mul]
    exact Nat.le_trans ha (Nat.add_le_add (Nat.le_trans R.maxCols capacity)
      (Nat.mul_le_mul_right b R.maxKeys))
  have eq : R.within R.cols = S := funext fun x => funext fun y => funext fun z => R.entries x y z
  rw [eq] at plan
  exact plan.mono (Nat.mul_le_mul_right _ le)

end MSSC.Pack.Route
