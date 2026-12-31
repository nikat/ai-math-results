import MSSC.PackRoute

/-! Linear weights, signs and repeated reads are incorporated in an
exact ordinary rank decomposition of a tile. -/
namespace MSSC.Pack
variable {X Y Z A B C : Type} {r h c f n m d : Nat} {S T : X → Y → Z → Int}

theorem Integral.mono (h : Integral S m) (le : m ≤ n) : Integral S n := by
  obtain ⟨I,rows,a,b,d,u,e⟩ := h
  exact ⟨I,rows,a,b,d,Nat.le_trans u le,e⟩

theorem Integral.zero : Integral (fun (_ : X) (_ : Y) (_ : Z) => 0) 0 :=
  ⟨Unit,[],fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,Nat.le_refl _,fun _ _ _ => rfl⟩

theorem Integral.add (u : Integral S m) (v : Integral T n) :
    Integral (fun x y z => S x y z + T x y z) (m+n) := by
  obtain ⟨I,l,a,b,d,g,e⟩ := u
  obtain ⟨J,p,x,y,z,k,f⟩ := v
  refine ⟨I ⊕ J,l.map Sum.inl ++ p.map Sum.inr,Sum.elim a x,Sum.elim b y,Sum.elim d z,?_,?_⟩
  · simpa using Nat.add_le_add g k
  · intro i j t
    simp only [accum_append,accum_map,Sum.elim_inl,Sum.elim_inr,e,f]

theorem Integral.linear (u : Integral S n) (l : A → Row X) (p : B → Row Y) (o : C → Row Z)
    (dl : ∀ i, Linear d (l i)) (dp : ∀ j, Linear d (p j)) (do' : ∀ k, Linear d (o k)) :
    Integral (fun i j k => l i 1 (fun x => p j 1 (fun y => o k 1 (S x y)))) n := by
  obtain ⟨I,rows,a,b,g,le,e⟩ := u
  refine ⟨I,rows,fun r i => l i 1 (a r),fun r j => p j 1 (b r),fun r k => o k 1 (g r),le,?_⟩
  intro i j k
  have eq : ∀ x y, S x y = fun z => accum rows (fun r => a r x * b r y * g r z) :=
    fun x y => funext fun z => (e x y z).symm
  simp only [eq,(dl _).dist,(dp _).dist,(do' _).dist,
    (dl _).mul_right,(dp _).mul_left,(dp _).mul_right,(do' _).mul_left]

theorem accum_get (l : List X) (f : X → Int) :
    accum (List.finRange l.length) (fun i => f l[i]) = accum l f := by
  have e : (List.finRange l.length).map l.get = l := by
    apply List.ext_getElem
    · simp
    · intro i h k; simp
  exact (accum_map _ l.get f).symm.trans (congrArg (fun xs => accum xs f) e)

namespace Route
variable (R : Route S r h c f)

def within (l : List R.Col) (x : X) (y : Y) (z : Z) := accum l (R.term x y z)

theorem tile (l : List R.Col) (key : R.Key) (same : ∀ i ∈ l, R.key i = key)
    (g : Integral (rectangle r l.length h) n) : Integral (R.within l) n := by
  let L := fun x (_ : Int) (f : Fin r × Fin h → Int) =>
    R.left key x * f (R.inputRow x,R.inner x)
  let B := fun y (_ : Int) (f : Fin h × Fin l.length → Int) =>
    accum (Pack.entries h l.length) (fun p => R.right l[p.2] p.1 y * f p)
  let O := fun z (_ : Int) (f : Fin r × Fin l.length → Int) =>
    accum (List.finRange l.length) (fun i => R.out l[i] z * f (R.outputRow z,i))
  have e := g.linear L B O (d:=0)
    (fun x => Linear.scale (Degree.const _ (R.left key x)) (Linear.probe _))
    (fun y => Linear.weighted (Pack.entries h l.length) (fun p => R.right l[p.2] p.1 y))
    (fun z => Linear.sum (List.finRange l.length)
      (fun i _ f => R.out l[i] z * f (R.outputRow z,i))
      (fun i _ => Linear.scale (Degree.const 0 _) (Linear.probe _)))
  refine Eq.mp (congrArg (fun T => Integral T n) ?_) e
  funext x y z
  dsimp only [L,B,O,within]
  rw [← accum_get l]
  simp only [← mul_accum]
  rw [accum_swap (Pack.entries h l.length) (List.finRange l.length) (fun p i =>
    R.left key x * (R.right l[p.2] p.1 y *
      (R.out l[i] z * rectangle r l.length h (R.inputRow x,R.inner x) p (R.outputRow z,i))))]
  apply accum_congr
  intro i _
  have h' := rectangular_sum (R.inputRow x,R.inner x) (R.outputRow z,i)
    (fun p => R.right l[p.2] p.1 y)
  unfold term
  rw [same l[i] (List.getElem_mem ..)]
  have p : ∀ a b c d : Int, a*(b*(c*d)) = a*c*(b*d) := by intros; ac_rfl
  simp only [p (R.left key x) _ (R.out l[i] z),mul_accum,h']
  by_cases eq : R.inputRow x = R.outputRow z <;> simp [eq] <;> ac_rfl

end Route
end MSSC.Pack
