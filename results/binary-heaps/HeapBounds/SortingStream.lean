import HeapBounds.SortingCalendar
import HeapBounds.PartnerPhysical
import HeapBounds.RoutedFinite

/-! A conditional price on one slot now suffices. The complete
sequence of earlier errors is its conditioning variable. -/
namespace HeapBounds.HeldSites.Calendar.Series
open HeapBounds.Inventory HeapBounds.Inventory.Lower HeapBounds.Inventory.Lower.Sorting
open HeapBounds.Inventory.Lower.Sorting.Parents HeapBounds.Inventory.Lower.Sorting.Parents.Tickets
open HeapBounds.Truncation.Concrete HeapBounds.Truncation.Concrete.Boundary
open Filter Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false
local instance : Fintype State := alphabet
set_option linter.concreteInstances false

abbrev Reading63 := ∀ k, Fin (2^k) → Sample k → ℝ

variable [LinearOrder State] (p : Series) (f : Join.Input → ℝ) (u : Reading63)

def quoted63 : Reading63 := fun k i s => p.costAt63 k s f i

def past63 (k : ℕ) (i : Fin (2^k)) (s : Sample k) : Fin (2^k) → ℝ :=
  fun j => if j < i then u k j s - p.quoted63 f k j s else 0

def Local63 : Prop :=
  ∀ k i, Regroup.Cond (fun _ => 1) (p.past63 f u k i) (u k i) (p.quoted63 f k i)

def Regular := ∀ᶠ k in atTop, ∀ s, Even (Fintype.card (p.used k s))

omit [LinearOrder State] in
theorem regular : Matching.physical.Regular := by
  filter_upwards [eventually_ge_atTop 6] with k h
  intro s
  rw [Fintype.card_coe,Matching.count]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,Nat.even_iff]
  norm_num
  omega

omit [LinearOrder State] in
theorem finite_bound {α : Type} [Finite α] (g : α → ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ i, |g i| ≤ B := by
  let _ := Fintype.ofFinite α
  exact ⟨∑ i, |g i|,sum_nonneg (fun _ _ => abs_nonneg _),
    fun i => single_le_sum (f:=fun j => |g j|) (fun _ _ => abs_nonneg _) (mem_univ i)⟩

omit [LinearOrder State] in
theorem price_bound : ∃ B, 0 ≤ B ∧ ∀ i, |f i| ≤ B := by
  let _ : Fintype thirtyOne.Pair := @Fintype.ofFinite _ first_finite
  let _ : Fintype thirtyOne.S := alphabet
  let _ : Fintype Join.Input := inferInstanceAs (Fintype (thirtyOne.Pair ⊕ (State × State)))
  exact finite_bound f

theorem quoted_bound {B : ℝ} (hb : 0 ≤ B) (hn : ∀ i, |f i| ≤ B)
    (k : ℕ) (i : Fin (2^k)) (s : Sample k) : |p.quoted63 f k i s| ≤ 64*B := by
  unfold quoted63 costAt63
  cases p.route k s i with
  | none => rw [Tickets.cost,abs_zero]; positivity
  | some r =>
    rw [Tickets.cost,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<64)]
    exact mul_le_mul_of_nonneg_left (rate_bound hn _ _ _) (by norm_num)

def Small63 (u : Reading63) := ∃ B, ∀ k i s, |u k i s| ≤ B

variable {p f u}

def meter63 (a : p.Local63 f u) (c : Small63 u) : Inventory.Stream where
  H k _ := Fin (2^k) → ℝ
  history := p.past63 f u
  paid := u
  price := p.quoted63 f
  localLaw := a
  previous _ i _ h := ⟨fun w => w i,fun _ => (ite_eq_left h).symm⟩
  bound := c.choose + 64 * (price_bound f).choose
  bounded k i s := (abs_sub _ _).trans (add_le_add (c.choose_spec k i s)
    (p.quoted_bound f (price_bound f).choose_spec.1 (price_bound f).choose_spec.2 k i s))

def measure (r : p.Regular) (hf : Stable f) (a : p.Local63 f u) (c : Small63 u) :
    p.parents.Observation f (Inventory.Stream.tally u) where
  stream := meter63 a c
  extra k s := p.cleanUp k s f
  bound := 2 * (price_bound f).choose
  nonneg := mul_nonneg (by norm_num) (price_bound f).choose_spec.1
  small k s j _ := p.cleanUp_bound k s (price_bound f).choose_spec.1
    (price_bound f).choose_spec.2 j
  realized := Eventually.of_forall fun _ _ => rfl
  counted := by
    filter_upwards [r] with k hk
    exact fun s => p.route_invoice k s (hk s) hf

end
end HeapBounds.HeldSites.Calendar.Series

#print axioms HeapBounds.HeldSites.Calendar.Series.measure
