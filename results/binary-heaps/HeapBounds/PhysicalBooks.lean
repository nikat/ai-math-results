import HeapBounds.PhysicalRows

/-! Recover the complete allocation book from all the staged local
histories, using that every ordinary or reserved row was used once. -/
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


theorem chosen_on (s : Inventory.Sample k) (i : Matching.Top k) :
    (chosen s i).1.enabled (chosen s i).2 s :=
  (physical.valid k (expand i)).enabled s _ _ (chosen_eq s i)

theorem covers (hk : 5 ≤ k) (s : Inventory.Sample k) (x : ℕ) (hx : x < 2^k/16) :
    ∃ i : Matching.Top k, (chosen s i).1.i = x ∨ (chosen s i).1.j = x := by
  let u := sheet (feasible hk s)
  obtain ⟨⟨z,b⟩,eq⟩ := u.rows.surjective ⟨x,hx⟩
  refine ⟨u.top z,?_⟩
  have a : chosen s (u.top z) = (u.place z,u.flag z) := by
    change u.atIndex (u.top z) = _
    rw [Sheet.atIndex,Equiv.symm_apply_apply]
  rw [a]
  cases b
  · exact Or.inl (congrArg (@Fin.val (2^k/16)) eq)
  · exact Or.inr (congrArg (@Fin.val (2^k/16)) eq)

def consistent (s t : Inventory.Sample k) :=
  ∀ i : Matching.Top k, Calendar.Recorded (chosen s i).1 s t (chosen s i).2

theorem reads (hk : 5 ≤ k) (z : consistent s t) (x : ℕ) (hx : x < 2^k/16) :
    readKinds (load s s x) = readKinds (load s t x) ∧
    (Allocation.ordinary s x → readCode (load s s x) = readCode (load s t x)) := by
  obtain ⟨i,h⟩ := covers hk s x hx
  let q := (chosen s i).1
  let d := (chosen s i).2
  obtain ⟨a,b,c,e⟩ := features (z i)
  rcases h with rfl|rfl
  · have L := read_first s s q.left q.right q.diff q.last
    have M := read_first s t q.left q.right q.diff q.last
    refine ⟨L.1.symm.trans (a.trans M.1),fun n => ?_⟩
    have on : q.enabled d s := chosen_on s i
    have ne : d = false := by
      cases m : d with
      | false => rfl
      | true => rw [m] at on; exact False.elim (n.2 on.1)
    exact L.2.symm.trans ((e ne).trans M.2)
  · have L := read_second s s q.left q.right q.diff q.last
    have M := read_second s t q.left q.right q.diff q.last
    exact ⟨L.1.symm.trans (b.trans M.1),fun _ => L.2.symm.trans (c.trans M.2)⟩

theorem onto (s : Inventory.Sample k) (c : Fin (2^k)) (h : c.val < 2^k/8) :
    ∃ i, i < 2^k/8 ∧ source s i = c := by
  let f (i : Fin (2^k/8)) : Fin (2^k/8) := ⟨_,(source_spec s _ i.isLt).1⟩
  have inj : Function.Injective f := fun x y e =>
    Fin.ext (source_injective s x.isLt y.isLt (Fin.ext (congrArg (@Fin.val (2^k/8)) e)))
  obtain ⟨x,e⟩ := (Finite.surjective_of_injective inj) ⟨c.val,h⟩
  exact ⟨x,x.isLt,Fin.ext (congrArg (@Fin.val (2^k/8)) e)⟩

theorem consistent.book (hk : 5 ≤ k) (z : consistent s t) : SameBook s t := by
  obtain ⟨u,hu⟩ := Nat.pow_dvd_pow 2 hk
  have m : Alike s t := by
    constructor
    intro c
    by_cases h : c.val < 2^k/8
    · obtain ⟨i,hi,eq⟩ := onto s c h
      rw [← eq]
      have a := (reads hk z (i/2) (by omega)).1
      rcases show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega with e|e
      · rw [e]
        exact congrArg Prod.fst a
      · rw [e]
        exact congrArg Prod.snd a
    · simp [seven,h]
  refine ⟨m,fun x hx => ?_⟩
  have q : load s t x = Allocation.row t x := by simp only [Allocation.row,load,m.sources]
  rw [← q]
  exact (reads hk z x hx.1).2 hx
end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.consistent.book
