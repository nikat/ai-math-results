import MSSC.FlowCurrent

/-! A count tape at an intermediate level permits a safe update of
every prefix minimum. At the last level the same tape implements the
postcondition of the counting program. -/
namespace MSSC.RAM.Flow.Refine
variable {n β k W : Nat} {f g : Table n} {m : Mem}

theorem Counts.result (counts : Counts W β β f g m)
    (hf : Bounded β f) (hg : Bounded β g) : Flow.Result β f g m := by
  refine ⟨counts.arrays.size,counts.arrays.bits,?_⟩
  intro s eq
  constructor
  · rw [eq,← pref_last hf,← pref_last hg]
    exact counts.minima
  · intro i
    rw [eq,← tag_last hf hg,← counts.zero i]
    have nonneg := (counts.nonneg i).1
    omega
  · intro i
    rw [eq,← tag_last hf hg,← counts.one i]
    have nonneg := (counts.nonneg i).2
    omega

theorem Counts.can_update (counts : Counts W β k f g m) (hk : k ≤ β)
    (bits : n+4*β+14 ≤ W) (i : Index n) : writable W m (recordAddr n i.val) := by
  obtain ⟨a,_,eq⟩ := (counts.minima i).1
  change pref β k f a + pref β k g (other i a) = m (recordAddr n i.val) at eq
  have left := pref_bound β k f a
  have right := pref_bound β k g (other i a)
  have cast : (2 : Int)^k = ↑((2 : Nat)^k) := by rw [Int.natCast_pow]; rfl
  rw [cast] at left right
  have fit (z : Int) (le : z.natAbs ≤ 2^(k+2)) : Data W z :=
    Nat.le_trans (Kron.width_of_pow le) (by omega)
  constructor
  · intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases cases with rfl|rfl|rfl
    · apply fit
      rw [Nat.add_zero,Nat.pow_succ,Nat.pow_succ]
      omega
    · exact (counts.fits i).1
    · exact (counts.fits i).2
  · intro b lo hi
    apply fit
    rw [Nat.pow_succ,Nat.pow_succ]
    omega

theorem Counts.next_min (counts : Counts W β k f g m) (hk : k ≤ β) (i : Index n) :
    MinimumOn (Valid i) (fun a => pref β (k+1) f a + pref β (k+1) g (other i a))
      (newValue m (recordAddr n i.val)) :=
  refine_one hk (counts.minima i) (counts.zero i) (counts.one i)

end MSSC.RAM.Flow.Refine
