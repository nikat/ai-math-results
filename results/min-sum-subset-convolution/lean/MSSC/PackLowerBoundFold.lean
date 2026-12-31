import MSSC.PackLowerBoundStep

/-! Each step determines one more leading bit of the first index.
The logical list may be exponentially long. -/
namespace MSSC.Edition2.Sort
open RAM RAM.Flow

theorem read_lower_steps {I : Type} {S : Scope I} {base key width steps : I → Nat}
    {xs : I → List Nat} (addr : Reads S base) (target : Reads S key)
    (count : Reads S (fun i => (xs i).length)) (cap : Poly S.n width)
    (ok : ∀ i, base i + (xs i).length ≤ S.h i)
    (live : ∀ i, Stored (S.data i) (base i) (xs i))
    (bound : ∀ i x, x ∈ xs i → x < 2^width i)
    (sorted : ∀ i, (xs i).Pairwise (· ≤ ·))
    (rounds : Reads S steps) (small : Poly S.n steps)
    (room : ∀ i, (xs i).length < 2^steps i) :
    Reads S (fun i => lower (xs i) (key i)) := by
  let L := fun i => lower (xs i) (key i)
  let a := fun i t => prefixAt (L i) (steps i-t)
  let data := fun i t => (a i t : Int)
  have init : Reads S (fun i => a i 0) := by
    apply (Reads.const S 0).congr
    intro i
    exact (prefix_zero (Nat.lt_of_le_of_lt (lower_le_length _ _) (room i))).symm
  suffices endval : Reads S (fun i => a i (steps i)) by
    exact endval.congr fun _ => by simp [a,prefixAt,L]
  apply Read.fold (d:=data) rounds small init
  let D := S.fold steps data
  let d := fun t : Cursor steps => steps t.1 - (t.2.val+1)
  have h := View.fold S steps data
  have r : Reads D d := (rounds.view h).sub ((Read.fold_index rounds data).add (Reads.const D 1))
  have bit : Reads D (fun i => 2^d i) :=
    (Reads.const D 2).power r ((small.view h).le fun i => Nat.sub_le ..)
  have size : Short (fun i : Cursor steps => S.n i.1) (fun i => data i.1 i.2.val) := by
    apply short_of_power (small.pre Sigma.fst)
    intro i
    dsimp only [data,a]
    rw [Int.natAbs_natCast]
    exact Nat.le_trans (prefix_le ..)
      (Nat.le_trans (lower_le_length ..) (Nat.le_of_lt (room _)))
  have prev : Reads D (fun i => prefixAt (L i.1) (d i+1)) := by
    have acc : Reads D (fun i => a i.1 i.2.val) := Read.acc (S:=S) (d:=data) size
    exact acc.congr fun i => congrArg (prefixAt (L i.1)) (by
      have := i.2.isLt
      unfold d
      omega)
  have len : Reads D (fun i => (xs i.1).length) := count.view h
  exact read_prefix_step (I:=Cursor steps) (S:=D) (d:=d) (xs:=fun t => xs t.1) (addr.view h) (target.view h)
    len (cap.view h) (fun i => ok i.1) (fun i => live i.1)
    (fun i => bound i.1) (fun i => sorted i.1) bit prev

end MSSC.Edition2.Sort
