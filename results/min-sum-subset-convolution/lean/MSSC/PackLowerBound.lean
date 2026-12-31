import MSSC.PackLowerBoundDigits
import MSSC.PackLowerBoundFold

/-! Locate the first index whose value is at least the given key.
The halving loop derives its own iteration budget from the array
length. No sentinel cell or promise on the number of matches is used. -/
namespace MSSC.Edition2.Sort
open RAM RAM.Flow

theorem read_lower {I : Type} {S : Scope I} {base key width : I → Nat}
    {xs : I → List Nat} (addr : Reads S base) (target : Reads S key)
    (count : Reads S (fun i => (xs i).length)) (cap : Poly S.n width)
    (ok : ∀ i, base i + (xs i).length ≤ S.h i)
    (live : ∀ i, Stored (S.data i) (base i) (xs i))
    (bound : ∀ i x, x ∈ xs i → x < 2^width i)
    (sorted : ∀ i, (xs i).Pairwise (· ≤ ·)) :
    Reads S (fun i => lower (xs i) (key i)) :=
  read_lower_steps addr target count cap ok live bound sorted
    count.significant count.bits_poly (fun _ => Significant.bits_lt _)

theorem read_interval {I : Type} {S : Scope I} {base key width u : I → Nat}
    {xs : I → List Nat} (addr : Reads S base) (target : Reads S key)
    (count : Reads S (fun i => (xs i).length)) (cap : Poly S.n width)
    (ok : ∀ i, base i + (xs i).length ≤ S.h i)
    (live : ∀ i, Stored (S.data i) (base i) (xs i))
    (bound : ∀ i x, x ∈ xs i → x < 2^width i)
    (sorted : ∀ i, (xs i).Pairwise (· ≤ ·))
    (payload : Reads S u) (small : Poly S.n u) :
    Reads S (fun i => (xs i).countP fun x => x/2^u i == key i) := by
  have step := (Reads.const S 2).power payload small
  have first := read_lower addr (target.mul step) count cap ok live bound sorted
  have next := read_lower addr ((target.add (Reads.const S 1)).mul step)
    count cap ok live bound sorted
  exact (next.sub first).congr fun _ => lower_interval ..

end MSSC.Edition2.Sort
