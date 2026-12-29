import HeapBounds.PartnerSchedule

/-!
# Conditional substitution after scheduling

Weights may use all seven-key types and every code of an ordinary
row. Partition by the embedding and use its exact transcript on
both the scheduled set and its complement.
-/
namespace HeapBounds.HeldSites.Calendar
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Inventory HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Inventory.Lower.Fifteen.Allocation HeapBounds.HeldVisit
open HeapBounds.HeldVisit.Posterior.Exact.Twin31 (Input)
open HeapBounds.HeldVisit.Posterior.Exact.Transfer31 (Balanced order)
open scoped Classical
noncomputable section

open Lower (compress)
open Finset
variable {k : ℕ} {s t : Sample k} {p : Slot k} {d : Bool}

def Slot.enabled (p : Slot k) (d : Bool) (s : Sample k) :=
  (if d then Reserved s p.i else ordinary s p.i) ∧ ordinary s p.j

theorem Alike.ordinary_eq (h : Alike s t) (i : ℕ) : ordinary s i ↔ ordinary t i :=
  and_congr_right fun _ => not_congr (h.reserved _)

theorem Alike.enabled_eq (h : Alike s t) (p : Slot k) (d : Bool) :
    p.enabled d s ↔ p.enabled d t := by
  cases d <;> simp only [Slot.enabled,Bool.false_eq_true,ite_false,ite_true] <;>
    exact and_congr (by first | exact h.reserved _ | exact h.ordinary_eq _) (h.ordinary_eq _)

theorem ext_row (a : Exterior p s t) {x : ℕ} (hx : x < 2^k/16)
    (ix : x ≠ p.i) (jx : x ≠ p.j) : row s x = load s t x := by
  have outside (u : Fin 15) : s (pairSite s hx u) = t (pairSite s hx u) := by
    apply a
    intro he
    rcases place_mem he with h|⟨v,h⟩|⟨v,h⟩
    · exact last_distinct s hx p.last u h.symm
    · exact pair_disjoint s hx p.left ix u v h.symm
    · exact pair_disjoint s hx p.right jx u v h.symm
  have eq : value s (2^k /16 + x - 1) = value t (2^k /16 + x - 1) := by
    rw [← freeSite_value s hx,← freeSite_value t hx]
    exact congrArg Fin.val (outside 0)
  have same (r : ℕ) (nr : r = 2*x ∨ r = 2*x+1) :
      seven s (source s r) = seven t (source s r) := by
    have i := p.left
    have j := p.right
    have hr : r < 2^k/8 := by omega
    apply block_equal a
    all_goals
      intro e
      have p := source_injective s hr (by omega) e
      omega
  simp only [Allocation.row,load,eq,same _ (.inl rfl),same _ (.inr rfl)]

structure SameBook (s t : Sample k) : Prop extends Alike s t where
  codes : ∀ x, ordinary s x → readCode (row s x) = readCode (row t x)

theorem book (a : Exterior p s t) (m : Recorded p s t d) (on : p.enabled d s) :
    SameBook s t := by
  have h := schedule a m
  refine ⟨h,?_⟩
  intro x hx
  have q : load s t x = row t x := by simp only [Allocation.row,load,h.sources]
  rw [← q]
  obtain ⟨_,_,j,i⟩ := features m
  by_cases ix : x = p.i
  · subst x
    have notHeld : d = false := by
      cases d
      · rfl
      · exact False.elim (hx.2 on.1)
    exact (read_first s s p.left p.right p.diff p.last).2.symm.trans
      ((i notHeld).trans (read_first s t p.left p.right p.diff p.last).2)
  by_cases jx : x = p.j
  · subst x
    exact (read_second s s p.left p.right p.diff p.last).2.symm.trans
      (j.trans (read_second s t p.left p.right p.diff p.last).2)
  exact congrArg readCode (ext_row a hx.1 ix jx)

def AllocationWeight (p : Slot k) (d : Bool) (W : Sample k → ℝ) :=
  (∀ s, ¬p.enabled d s → W s = 0) ∧ (∀ s t, SameBook s t → W s = W t)

theorem weight_eq {W : Sample k → ℝ} (w : AllocationWeight p d W)
    (a : Exterior p s t) (m : Recorded p s t d) : W s = W t := by
  by_cases on : p.enabled d s
  · exact w.2 s t (book a m on)
  · rw [w.1 s on,w.1 t (mt ((schedule a m).enabled_eq p d).mpr on)]

theorem substitute (p : Slot k) (d : Bool) (F : Ranks 31 → ℝ)
    (b : Balanced (observed d) F) (W : Sample k → ℝ) (w : AllocationWeight p d W) :
    ∑ s, F (compress (p.site s) s) * W s = 0 := by
  let E := univ.image p.site
  let V := fun e s => if p.site s = e then W s else 0
  have each (e : Fin 31 ↪ Fin (2^k-1)) : ∑ s, F (compress e s) * V e s = 0 := by
    apply b.transfer e (V e)
    intro s t a m
    by_cases left : p.site s = e
    · subst e
      have same := (schedule (p:=p) a (d:=d) m).places p
      simp only [V,← same,ite_true]
      exact weight_eq w a m
    · have right : p.site t ≠ e := by
        intro h
        subst e
        exact left ((schedule (s:=t) (t:=s) (p:=p) (fun j hj => (a j hj).symm)
          (d:=d) m.symm).places p).symm
      simp only [V,ite_eq_right left,ite_eq_right right]
  have part (s : Sample k) :
      F (compress (p.site s) s) * W s = ∑ e ∈ E, F (compress e s) * V e s := by
    rw [sum_eq_single_of_mem (p.site s) (mem_image_of_mem _ (mem_univ s))]
    · simp only [V,ite_true]
    · intro e _ ne
      simp only [V,ite_eq_right (Ne.symm ne),mul_zero]
  rw [sum_congr rfl (fun s _ => part s),sum_comm]
  exact sum_eq_zero (fun e _ => each e)

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.book
#print axioms HeapBounds.HeldSites.Calendar.substitute
