import HeapBounds.PartnerHistory

/-!
# Local and ambient codes of a scheduled pair

Keep the two addresses fixed while changing their ambient ranks.
Each local mark and each completed row code can be read back from
the four original sevens and the two free slots.
-/
namespace HeapBounds.HeldSites.Calendar
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Inventory HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Inventory.Lower.Fifteen.Allocation HeapBounds.HeldVisit
open HeapBounds.HeldVisit.Posterior.Exact.Twin31 (Input)
open HeapBounds.HeldVisit.Posterior.Exact.Transfer31 (Balanced order)
open scoped Classical
noncomputable section

open Lower (compress block)
variable {k i j y : ℕ} {s t : Sample k}

def first : Fin 15 ↪ Fin 31 where
  toFun x := ⟨x.val+1,by omega⟩
  inj' := by intro u v h; exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

def second : Fin 15 ↪ Fin 31 where
  toFun x := ⟨x.val+16,by omega⟩
  inj' := by intro u v h; exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

def scan7 (q : Fin 15 ↪ Fin 31) (a : Fin 7 ↪ Fin 15) : SevenInput :=
  ⟨q (a 0),q (a 1),q (a 2),q (a 3),q (a 4),q (a 5),q (a 6)⟩

def scan (q : Fin 15 ↪ Fin 31) : ReadyInput :=
  ⟨q 0,scan7 q left7,scan7 q right7⟩

def load (s t : Sample k) (i : ℕ) : Lower.Fifteen.Row :=
  ⟨value t (2^k / 16 + i - 1),seven t (source s (2*i)),seven t (source s (2*i+1))⟩

def readCode (a : Lower.Fifteen.Row) := OrdinaryFifteen.tag a.x a.a a.b
def readKinds (a : Lower.Fifteen.Row) := (kind a.a,kind a.b)

theorem inspect7 (t : Sample k) (e : Fin 31 ↪ Fin (2^k-1)) (q : Fin 15 ↪ Fin 31)
    (p : Fin 15 ↪ Fin (2^k-1)) (same : ∀ x, e (q x) = p x) (a : Fin 7 ↪ Fin 15) :
    liftBlock (expand31 t e) ((scan7 q a).view (value (compress e t))) =
      (sevenAt p a).view (value t) := by
  have eq (x : Fin 15) : expand31 t e (value (compress e t) (q x).val) =
      value t (p x).val := by
    rw [expand31_input t e _ (q x).isLt,same]
  simp only [scan7,sevenAt,SevenInput.view,OrdinaryFifteen.lift_seven (expand31_strict t e),eq]

theorem read (s t : Sample k) (hi : i < 2^k/16) (e : Fin 31 ↪ Fin (2^k-1))
    (q : Fin 15 ↪ Fin 31) (eq : ∀ x, e (q x) = pairSite s hi x) :
    kinds (scan q) (value (compress e t)) = readKinds (load s t i) ∧
    tag (scan q) (value (compress e t)) = readCode (load s t i) := by
  have h : 2*i < 2^k/8 := by omega
  have j : 2*i+1 < 2^k/8 := by omega
  have ne : source s (2*i) ≠ source s (2*i+1) :=
    fun g => by have := source_injective s h j g; omega
  have u := (source_spec s _ h).1
  have v := (source_spec s _ j).1
  have x := inspect7 t e q (pairSite s hi) eq left7
  have y := inspect7 t e q (pairSite s hi) eq right7
  rw [sevenAt_view t _ _ _ u (sites_left hi u v ne)] at x
  rw [sevenAt_view t _ _ _ v (sites_right hi u v ne)] at y
  have r : expand31 t e (value (compress e t) (q 0).val) =
      value t (2^k / 16 + i - 1) := by
    rw [expand31_input t e _ (q 0).isLt,eq]; rfl
  simp only [readKinds,readCode,load,← x,← y,← r,tag,scan,kinds,OrdinaryFifteen.tag,
    observe_lift (expand31_strict t e),marks_lift]
  exact ⟨rfl,trivial⟩

variable (s t : Sample k) (hi : i < 2^k/16) (hj : j < 2^k/16) (ne : i ≠ j) (hy : y < 2^k/32)

theorem first_at (x : Fin 15) :
    matchSite s hi hj ne hy (first x) = pairSite s hi x := by
  have a : (first x).val = x.val+1 := rfl
  simp [matchSite,a,show first x ≠ 0 by omega,show x.val+1 < 16 by omega]

theorem second_at (x : Fin 15) :
    matchSite s hi hj ne hy (second x) = pairSite s hj x := by
  have a : (second x).val = x.val+16 := rfl
  simp [matchSite,a,show second x ≠ 0 by omega]

theorem read_first :
    let e := matchSite s hi hj ne hy
    kinds both.left (value (compress e t)) = readKinds (load s t i) ∧
    tag both.left (value (compress e t)) = readCode (load s t i) :=
  read s t hi _ first (first_at s hi hj ne hy)

theorem read_second :
    let e := matchSite s hi hj ne hy
    kinds both.right (value (compress e t)) = readKinds (load s t j) ∧
    tag both.right (value (compress e t)) = readCode (load s t j) :=
  read s t hj _ second (second_at s hi hj ne hy)

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.read_first
#print axioms HeapBounds.HeldSites.Calendar.read_second
