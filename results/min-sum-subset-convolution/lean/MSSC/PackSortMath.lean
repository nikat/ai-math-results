import MSSC.OrderMath
import MSSC.PackArray

/-! Stable binary passes, projected to unsigned keys. Duplicates are
retained, including equal records written at distinct addresses. -/
namespace MSSC.Edition2.Sort
open RAM RAM.Flow

def keep (bit side x : Nat) := decide (x / 2^bit % 2 = side)
def part (xs : List Nat) (bit : Nat) :=
  xs.filter (keep bit 0) ++ xs.filter (keep bit 1)
def arrange (xs : List Nat) (k : Nat) :=
  (OrderK.arrange (xs.map fun x => (x,0)) k).map Prod.fst

theorem start (xs : List Nat) : arrange xs 0 = xs := by
  simp [arrange,OrderK.arrange,Function.comp_def]

theorem step (xs : List Nat) (k : Nat) : arrange xs (k+1) = part (arrange xs k) k := by
  unfold arrange part
  rw [OrderK.arrange,OrderK.partition,List.map_append,List.filter_map,List.filter_map]
  rfl

theorem perm (xs : List Nat) (k : Nat) : xs.Perm (arrange xs k) := by
  exact (show (arrange xs k).Perm xs from by
    simpa [arrange,Function.comp_def] using
      (OrderK.arrange_perm (xs.map fun x => (x,0)) k).map Prod.fst).symm

theorem sorted {xs : List Nat} {k : Nat} (bound : ∀ x ∈ xs, x < 2^k) :
    (arrange xs k).Pairwise (· ≤ ·) := by
  apply List.pairwise_map.mpr
  apply OrderK.arrange_sorted
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact bound _ ha

theorem length_part (xs : List Nat) (k : Nat) : (part xs k).length = xs.length := by
  have h : keep k 1 = fun x => !keep k 0 x := by
    funext x
    rcases Nat.mod_two_eq_zero_or_one (x / 2^k) with h | h <;> simp [keep,h]
  unfold part
  rw [h]
  exact (List.filter_append_perm _ _).length_eq

def Stored (m : Mem) (b : Nat) (xs : List Nat) : Prop :=
  ∀ j (h : j < xs.length), m (b+j) = (xs[j] : Int)

def val (xs : List Nat) (u : Nat) : Int := ↑(xs[u]?.getD 0)

def lay (m : Mem) (b : Nat) (xs : List Nat) : Mem :=
  region m b xs.length (val xs)

theorem in_lay (m : Mem) (b : Nat) (xs : List Nat) :
    Stored (lay m b xs) b xs := by
  intro j hj
  simp [lay,region_at _ _ _ hj,val,List.getElem?_eq_getElem hj]

theorem out_lay (m : Mem) (b : Nat) (xs : List Nat) (j : Nat)
    (hj : j < b ∨ b+xs.length ≤ j) : lay m b xs j = m j := by
  exact ite_eq_right (by omega)

theorem lay_append (m : Mem) (b : Nat) (xs : List Nat) (v : Nat) :
    write (lay m b xs) (b+xs.length) (↑v) = lay m b (xs++[v]) := by
  have eq : lay m b xs = region m b xs.length (val (xs++[v])) := by
    funext i
    unfold lay region val
    split
    · rw [List.getElem?_append_left (by omega)]
    · rfl
  have endval : val (xs++[v]) xs.length = ↑v := by simp [val]
  rw [eq,← endval,region_step]
  simp [lay]

end MSSC.Edition2.Sort
