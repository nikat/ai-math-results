import MSSC.PackLowerBoundMath
import MSSC.PackPointer
import MSSC.PackFiniteRead
import MSSC.PackDigits

/-! One bisection step. Load a cell only on the branch where
the prospective index is in the half-open interval of records. -/
namespace MSSC.Edition2.Sort
open RAM RAM.Flow
variable {I : Type} {S : Scope I} {base key width d : I → Nat} {xs : I → List Nat}

theorem read_prefix_step
    (addr : Reads S base) (target : Reads S key)
    (count : Reads S (fun i => (xs i).length)) (cap : Poly S.n width)
    (ok : ∀ i, base i + (xs i).length ≤ S.h i)
    (live : ∀ i, Stored (S.data i) (base i) (xs i))
    (bound : ∀ i x, x ∈ xs i → x < 2^width i)
    (sorted : ∀ i, (xs i).Pairwise (· ≤ ·))
    (step : Reads S (fun i => 2^d i))
    (prev : Reads S (fun i => prefixAt (lower (xs i) (key i)) (d i + 1))) :
    Reads S (fun i => prefixAt (lower (xs i) (key i)) (d i)) := by
  let test := fun i => prefixAt (lower (xs i) (key i)) (d i+1) + 2^d i
  have pos (i) : 0 < test i := Nat.add_pos_right _ (Nat.two_pow_pos _)
  have r : Reads S test := prev.add step
  have idx := r.sub (Reads.const S 1)
  apply idx.on_lt count
  · intro J D p h inside
    let j := fun t => test (p t) - 1
    have fits (t) : j t < (xs (p t)).length := inside t
    have eq (t) : D.data t (base (p t)+j t) =
        ((xs (p t))[j t]'(fits t) : Int) := by
      rw [h.data]
      exact live _ _ _
    have access : Reads D (fun t => (xs (p t))[j t]'(fits t)) := by
      have location := (addr.view h).add (idx.view h)
      have extent (t) : base (p t)+j t < D.h t := by
        rw [h.high]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (fits t) _) (ok _)
      have size : Short D.n (fun t => D.data t (base (p t)+j t)) := by
        apply short_of_power (cap.view h)
        intro t
        rw [eq,Int.natAbs_natCast]
        exact Nat.le_of_lt (bound _ _ (List.getElem_mem (fits t)))
      exact (location.load extent size).congr eq
    apply (access.ite_lt (target.view h) (r.view h) (prev.view h)).congr
    intro t
    rw [prefix_step _ (d (p t))]
    have iff := lt_lower_iff (key:=key (p t)) (sorted (p t)) (fits t)
    have a := pos (p t)
    dsimp only [j,test] at *
    split <;> split <;> omega
  · intro J D p h outside
    apply (prev.view h).congr
    intro t
    rw [prefix_step _ (d (p t))]
    have a : test (p t) - 1 ≥ (xs (p t)).length := outside t
    have hp := pos (p t)
    have b := lower_le_length (xs (p t)) (key (p t))
    dsimp only [test] at *
    split <;> omega

end MSSC.Edition2.Sort
