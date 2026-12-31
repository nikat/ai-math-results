import HeapBounds.Bias
import HeapBounds.ShortGrid

/-! The first assertion in the second-order note. This uses the concrete
    programs and the exact height tail. It does not cover unequal trees. -/
namespace HeapBounds.PerfectCost
open Inventory Inventory.Bias Inventory.Pairing ConcreteRun
open Truncation Truncation.Concrete Truncation.Concrete.Boundary Filter
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option Elab.async false
set_option linter.concreteInstances false

/-- k is the number of levels. The last priced height is k-1. -/
def Close (a b : ℕ → ℝ) := Small (fun k => |a k-b (k-1)|)

theorem Close.add {a b x y} (h : Close a x) (f : Close b y) :
    Close (fun k => a k+b k) (fun j => x j+y j) := by
  unfold Close at *
  apply (h.add f).bound
  intro k
  rw [add_sub_add_comm]
  exact abs_add_le _ _

theorem from_mix {a b} (p : Mix a b (fun _ _ => 1) 1) : Close a b :=
  p.bias (.const 1)

theorem price {L : ℕ → Ledger} {seq : Sequences}
    (p : Routed.Bills L seq) (ok : ∀ᶠ k in atTop, (L k).valid k) :
    Close (fun k => (L k).f8) seq.sum := by
  have g := ((from_mix p.g6).add (from_mix p.g7)).add (from_mix p.g8)
  have j := ((from_mix p.j6).add (from_mix p.j7)).add (from_mix p.j8)
  have c := (((from_mix p.ordinary).add (from_mix p.firstFive)).add g).add j
  unfold Close at *
  apply c.mono
  filter_upwards [ok] with k hk
  rw [Ledger.cancel hk, Sequences.sum]

/-- The bound applies to the concrete program from the ledger, for any
    fixed orders on all four alphabets. Both sides use the same program. -/
theorem actual [LinearOrder Lower.Sorting.State] [LinearOrder layer5.S]
    [LinearOrder layer6.S] [LinearOrder layer7.S] :
    ∃ B : ℝ, ∀ᶠ K : ℕ in atTop, ∃ (s : Tree) (p : Prog),
      Perfect (K+1) s ∧ Fits s.keys.length s ∧ Good s.keys.length s p ∧
      mean s.keys.length p = (book (K+1)).f8 * (2:ℝ)^(K+1) ∧
      |mean s.keys.length p - coefficient * (s.keys.length:ℝ) + K| ≤ B := by
  obtain ⟨m⟩ := bills
  obtain ⟨c,hc⟩ := price m valid
  refine ⟨c+12,?_⟩
  have shift : Tendsto (fun K : ℕ => K+1) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with k hk
    omega
  filter_upwards [shift.eventually hc,shift.eventually valid,eventually_ge_atTop 8] with K he hv hK
  obtain ⟨s,p,hs,fs,g,mn⟩ := hv.2.2.2.2
  refine ⟨s,p,hs,fs,g,mn,?_⟩
  have size : (s.keys.length:ℝ)+1 = (2:ℝ)^(K+1) := by exact_mod_cast hs.count
  have t := ShortGrid.signed_tail K hK
  have pos : (0:ℝ) < 2^(K+1) := by positivity
  change |(book (K+1)).f8 - kernels.series.sum K| ≤ c/(2:ℝ)^(K+1) at he
  rw [le_div_iff₀ pos,← abs_of_pos pos,← abs_mul] at he
  obtain ⟨lo,hi⟩ := abs_le.mp he
  have tl := (div_le_iff₀ pos).mp t.1
  have th := (le_div_iff₀ pos).mp t.2
  have n := congrArg (coefficient * ·) size
  rw [mn,abs_le]
  constructor <;> linarith only [lo,hi,tl,th,n,coefficient_limit.2.1,coefficient_limit.2.2]

@[instance_reducible] private def indexOrder (α : Type) [Fintype α] : LinearOrder α :=
  LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective

/-- On 2^(K+1)-1 keys there is an admissible program with mean
    rho times the number of keys, minus K, up to a bounded term. -/
theorem second_term :
    ∃ B : ℝ, ∀ᶠ K : ℕ in atTop, ∃ p : Prog, AdmissibleAt (2^(K+1)-1) p ∧
      |mean (2^(K+1)-1) p - coefficient * ((2^(K+1)-1:ℕ):ℝ) + K| ≤ B := by
  obtain ⟨b,h⟩ := @actual (@indexOrder Lower.Sorting.State Lower.Sorting.alphabet)
    (@indexOrder layer5.S Routed.states) (@indexOrder layer6.S s6) (@indexOrder layer7.S s7)
  refine ⟨b,?_⟩
  filter_upwards [h] with K hK
  obtain ⟨s,p,hs,fs,g,_,cost⟩ := hK
  have cover {k t} (ht : Perfect k t) : Complete k t := by
    induction ht with
    | zero => exact .zero
    | step _ r a _ => exact .left a r
  have len : s.keys.length = 2^(K+1)-1 := by rw [← hs.count]; omega
  rw [len] at fs g cost
  exact ⟨p,⟨_,s,cover hs,fs,len,g⟩,cost⟩

#print axioms price
#print axioms actual
#print axioms second_term

end
end HeapBounds.PerfectCost
