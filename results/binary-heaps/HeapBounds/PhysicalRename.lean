import HeapBounds.PhysicalBill

/-! Renaming a prepared row commutes with its complete comparison tree. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Encoding Upper Upper.Realization
open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower.Fifteen Inventory.Lower.Fifteen.Allocation
open scoped Classical
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 12000
set_option Elab.async false

variable {k : ℕ} {s t : Inventory.Sample k}



open OrdinaryFifteen (put7 down7 fill7)

variable (ρ : ℕ → ℕ)

def map7 (a : SevenInput) : SevenInput := ⟨ρ a.x,ρ a.a,ρ a.b,ρ a.i,ρ a.j,ρ a.s,ρ a.t⟩
def map15 (a : ReadyInput) : ReadyInput := ⟨ρ a.x,map7 ρ a.a,map7 ρ a.b⟩

theorem rename_gt (x y : ℕ) {p q u v : Prog} (h : p.relabel ρ = u) (j : q.relabel ρ = v) :
    (greater x y p q).relabel ρ = greater (ρ x) (ρ y) u v := by
  rw [← h,← j]
  rfl

theorem rename_make3 (x y z : ℕ) (f g : Triple → Prog)
    (h : ∀ a, (f a).relabel ρ = g (liftTriple ρ a)) :
    (make3 x y z f).relabel ρ = make3 (ρ x) (ρ y) (ρ z) g := by
  unfold make3 insert3
  exact rename_gt _ _ _ (rename_gt _ _ _ (h _) (h _)) (rename_gt _ _ _ (h _) (h _))

theorem rename_down (x : ℕ) (a b : Triple) (f g : Block → Prog)
    (h : ∀ t, (f t).relabel ρ = g (liftBlock ρ t)) :
    (down7 x a b f).relabel ρ = down7 (ρ x) (liftTriple ρ a) (liftTriple ρ b) g := by
  have p (l r : ℕ) :
      (put7 x l r a b f).relabel ρ =
        put7 (ρ x) (ρ l) (ρ r) (liftTriple ρ a) (liftTriple ρ b) g := by
    simp only [put7,greater,Prog.relabel,h,liftBlock,liftTriple]
  by_cases c : a.known
  · simp only [down7,c,show (liftTriple ρ a).known = true from c,ite_true,p]
    rfl
  · simp only [down7,ite_eq_right c,ite_eq_right (show ¬(liftTriple ρ a).known from c)]
    exact rename_gt _ _ _ (p _ _) (p _ _)

theorem rename_seven (a : SevenInput) (f g : Block → Prog)
    (h : ∀ t, (f t).relabel ρ = g (liftBlock ρ t)) :
    (a.make f).relabel ρ = (map7 ρ a).make g := by
  unfold SevenInput.make fill7
  apply rename_make3
  intro u
  apply rename_make3
  intro v
  exact rename_gt _ _ _ (rename_down _ _ _ _ f g h) (rename_down _ _ _ _ f g h)

theorem rename_align (x : ℕ) (w : Block) (f g : Block → Prog)
    (h : ∀ t, (f t).relabel ρ = g (liftBlock ρ t)) :
    (align7 x w f).relabel ρ = align7 (ρ x) (liftBlock ρ w) g := by
  by_cases c : w.known
  · simp only [align7,c,show (liftBlock ρ w).known = true from c,ite_true]
    exact rename_down _ _ _ _ f g h
  · simp only [align7,ite_eq_right c,ite_eq_right (show ¬(liftBlock ρ w).known from c)]
    exact rename_gt _ _ _ (rename_down _ _ _ _ f g h) (rename_down _ _ _ _ f g h)

theorem rename_fill (x : ℕ) (w u : Block) :
    (fillReady x w u stop).relabel ρ =
      fillReady (ρ x) (liftBlock ρ w) (liftBlock ρ u) stop := by
  unfold fillReady
  apply rename_gt
  all_goals
    apply rename_align
    intro t
    cases a : t.known <;> simp only [placeReady,stop,greater,Prog.relabel,Tree.relabel,liftBlock,
      a,Bool.false_eq_true,ite_true,ite_false]

theorem rename_stage (d : Bool) (a : ReadyInput) :
    (stage d a).relabel ρ = stage d (map15 ρ a) := by
  cases d with
  | false =>
    simp only [stage,Bool.false_eq_true,ite_false,ReadyInput.make,map15]
    apply rename_seven
    intro u
    apply rename_seven
    intro v
    exact rename_fill _ _ _ _
  | true =>
    simp only [stage,ite_true,orientTwo,map15]
    apply rename_seven
    intro u
    apply rename_seven
    intro v
    rfl

theorem scan_eq {x : ℕ} (hx : x < 2^k/16)
    (e : Fin 31 ↪ Fin (2^k-1)) (q : Fin 15 ↪ Fin 31)
    (h : ∀ i, e (q i) = pairSite s hx i) :
    map15 (labelMap e) (scan q) = fromRow s hx := by
  have r (i) : labelMap e (q i).val = (pairSite s hx i).val := by
    rw [labelMap_apply e (q i).isLt,h]
  simp only [map15,map7,scan,scan7,fromRow,sevenAt,r]

end
end HeapBounds.HeldVisit.Physical


#print axioms HeapBounds.HeldVisit.Physical.rename_stage
