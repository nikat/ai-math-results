import HeapBounds.AllSizes

/-! Sorting the exposed labels of several heaps by actual comparisons. -/

namespace HeapBounds.Repack

variable {N : ℕ} {α β : Type}

/-- A comparison procedure with an intermediate result of arbitrary type.
A continuation turns it into an ordinary heap program. -/
def Can (b : Ranks N → ℕ) (P : Ranks N → α → Prop) : Prop :=
  ∀ next : α → Prog, ∃ p : Prog, ∀ σ, ∃ a,
    P σ a ∧ p.run (value σ) = (next a).run (value σ) ∧
    p.cost (value σ) ≤ b σ + (next a).cost (value σ) ∧
    ((next a).Uses (value σ) (List.range N) → p.Uses (value σ) (List.range N))

namespace Can

variable {b c : Ranks N → ℕ} {P : Ranks N → α → Prop} {Q : Ranks N → β → Prop}

theorem pure (a : α) (h : ∀ σ, P σ a) : Can b P :=
  fun f => ⟨f a,fun σ => ⟨a,h σ,rfl,by omega,id⟩⟩

theorem weaken (p : Can b P) {R : Ranks N → α → Prop} (le : ∀ σ, b σ ≤ c σ)
    (h : ∀ σ a, P σ a → R σ a) : Can c R := by
  intro f
  obtain ⟨q,hq⟩ := p f
  refine ⟨q,fun σ => ?_⟩
  obtain ⟨a,ha,e,t,u⟩ := hq σ
  exact ⟨a,h σ a ha,e,by have := le σ; omega,u⟩

theorem seq (p : Can b P) (k : ∀ a, (∃ σ, P σ a) →
    Can c (fun σ y => P σ a → Q σ y)) : Can (fun σ => b σ + c σ) Q := by
  classical
  intro f
  have cont (a : α) : ∃ r : Prog, ∀ σ, P σ a → ∃ y, Q σ y ∧
      r.run (value σ) = (f y).run (value σ) ∧
      r.cost (value σ) ≤ c σ + (f y).cost (value σ) ∧
      ((f y).Uses (value σ) (List.range N) → r.Uses (value σ) (List.range N)) := by
    by_cases h : ∃ σ, P σ a
    · obtain ⟨r,hr⟩ := k a h f
      refine ⟨r,fun σ ha => ?_⟩
      obtain ⟨y,hy,e,t,u⟩ := hr σ
      exact ⟨y,hy ha,e,t,u⟩
    · exact ⟨.pure .nil,fun σ ha => (h ⟨σ,ha⟩).elim⟩
  choose next hnext using cont
  obtain ⟨q,hq⟩ := p next
  refine ⟨q,fun σ => ?_⟩
  obtain ⟨a,ha,e,t,u⟩ := hq σ
  obtain ⟨y,hy,e',t',u'⟩ := hnext a σ ha
  exact ⟨y,hy,e.trans e',by dsimp; omega,u ∘ u'⟩

theorem map (p : Can b P) (le : ∀ σ, b σ ≤ c σ)
    (h : ∀ a, (∃ σ, P σ a) → ∃ y, ∀ σ, P σ a → Q σ y) : Can c Q := by
  have a : Can (fun σ => b σ + 0) Q := p.seq (by
    intro x hx
    obtain ⟨y,hy⟩ := h x hx
    exact pure y hy)
  exact a.weaken (by simpa using le) (fun _ _ => id)

theorem test (x y : ℕ) (hx : x < N) (hy : y < N)
    (l : Can b (fun σ a => value σ y ≤ value σ x → P σ a))
    (r : Can b (fun σ a => value σ x < value σ y → P σ a)) :
    Can (fun σ => 1 + b σ) P := by
  intro f
  obtain ⟨a,ha⟩ := l f
  obtain ⟨z,hz⟩ := r f
  refine ⟨.cmp x y a z,fun σ => ?_⟩
  by_cases h : value σ x ≥ value σ y
  · obtain ⟨w,hw,e,t,u⟩ := ha σ
    refine ⟨w,hw h,by simpa [Prog.run,h] using e,?_,?_⟩
    · simp only [Prog.cost,ite_eq_left h]; omega
    · simpa [Prog.Uses,h,hx,hy] using u
  · obtain ⟨w,hw,e,t,u⟩ := hz σ
    refine ⟨w,hw (lt_of_not_ge h),by simpa [Prog.run,h] using e,?_,?_⟩
    · simp only [Prog.cost,ite_eq_right h]; omega
    · simpa [Prog.Uses,h,hx,hy] using u

end Can

abbrev Item := ℕ × Tree
def earlier (σ : Ranks N) (a b : Item) : Bool := decide (value σ b.1 ≤ value σ a.1)
def Safe (N : ℕ) (l : List Item) : Prop := ∀ a ∈ l, a.1 < N

def Sorted (σ : Ranks N) (xs : List Item) :=
  xs.Pairwise (fun a b => earlier σ a b = true)

theorem canMerge (xs ys : List Item) (hx : Safe N xs) (hy : Safe N ys) :
    Can (fun _ : Ranks N => xs.length + ys.length)
      (fun σ a => a = List.merge xs ys (earlier σ)) := by
  match xs,ys with
  | [],ys => exact Can.pure ys (by simp)
  | xs,[] => exact Can.pure xs (by simp)
  | x::xs,y::ys =>
    have lx := hx x (by simp)
    have ly := hy y (by simp)
    have a := canMerge xs (y::ys) (fun i hi => hx i (by simp [hi])) hy
    have b := canMerge (x::xs) ys hx (fun i hi => hy i (by simp [hi]))
    rw [show (fun _ : Ranks N => (x::xs).length + (y::ys).length) =
      fun _ => 1 + (xs.length + ys.length + 1) by funext; simp; omega]
    apply Can.test x.1 y.1 lx ly
    · apply a.map (by simp; omega)
      intro v _
      refine ⟨x::v,fun σ e h => ?_⟩
      rw [List.merge,e,ite_eq_left (by simpa [earlier] using h)]
    · apply b.map (by simp; omega)
      intro v _
      refine ⟨y::v,fun σ e h => ?_⟩
      rw [List.merge,e,ite_eq_right (by simpa [earlier] using h)]
termination_by xs.length + ys.length
decreasing_by all_goals simp

theorem canSort (d : ℕ) (xs : List Item) (safe : Safe N xs) (cap : xs.length ≤ 2^d) :
    Can (fun _ : Ranks N => d * xs.length) (fun σ a => List.Perm a xs ∧ Sorted σ a) := by
  induction d generalizing xs with
  | zero =>
    apply Can.pure xs
    intro σ
    refine ⟨.refl _,?_⟩
    match xs with
    | [] => exact .nil
    | [_] => exact List.pairwise_singleton _ _
    | _ :: _ :: _ => simp at cap
  | succ d ih =>
    let l := xs.take (2^d)
    let r := xs.drop (2^d)
    have e : l ++ r = xs := List.take_append_drop _ _
    have sl : Safe N l := fun a ha => safe a (e ▸ List.mem_append_left _ ha)
    have sr : Safe N r := fun a ha => safe a (e ▸ List.mem_append_right _ ha)
    have a := ih l sl (by simp [l])
    have b := ih r sr (by rw [pow_succ] at cap; simp only [r,List.length_drop]; omega)
    have len : l.length + r.length = xs.length := by rw [← List.length_append,e]
    rw [show (fun _ : Ranks N => (d+1)*xs.length) = fun _ =>
        d*l.length + (d*r.length + (l.length+r.length)) by
      funext; rw [← len]; ring]
    apply a.seq
    intro u hu
    obtain ⟨_,pu,_⟩ := hu
    apply b.seq
    intro w hw
    obtain ⟨_,pw,_⟩ := hw
    have su : Safe N u := fun i hi => sl i (pu.mem_iff.mp hi)
    have sw : Safe N w := fun i hi => sr i (pw.mem_iff.mp hi)
    apply (canMerge u w su sw).weaken (by simp [pu.length_eq,pw.length_eq])
    intro σ z eq hw hu
    subst z
    constructor
    · exact (List.merge_perm_append _).trans ((pu.append pw).trans (by rw [e]))
    · apply List.pairwise_merge (le:=earlier σ) _ _ _ _ hu.2 hw.2
      · simp only [earlier,decide_eq_true_eq]
        exact fun _ _ _ h g => le_trans g h
      · simp only [earlier,Bool.or_eq_true,decide_eq_true_eq]
        exact fun _ _ => le_total _ _

end HeapBounds.Repack
