import MSSC.PackScope

/-! A program bounded by H cannot observe or modify the tail from H
onwards. The argument applies to every indirect address. -/
namespace MSSC.Edition2
open RAM RAM.Flow

def fence (H : Nat) (tail m : Mem) : Mem := fun j => if j < H then m j else tail j

namespace Fence

variable {H W i j : Nat} {m t : Mem} {x : Int}

theorem inside (tail m : Mem) (a : Addr H W i) : fence H tail m i = m i := ite_eq_left a.high

theorem update (tail m : Mem) (a : Addr H W i) :
    fence H tail (write m i x) = write (fence H tail m) i x := by
  funext j
  by_cases h : j=i
  · subst j
    rw [inside _ _ a,write_same,write_same]
  · simp only [fence,write,h,↓reduceIte]

theorem single {o : Op} (tail : Mem) (h : Single H W o m t) :
    Single H W o (fence H tail m) (fence H tail t) := by
  cases h with
  | literal d v => rw [update _ _ d]; exact .literal d v
  | @binary op mem i j k d a b v =>
    rw [update _ _ d,← inside tail m a,← inside tail m b]
    exact .binary op d a b (by rw [inside _ _ a,inside _ _ b];exact v)
  | @load mem i j d r a v =>
    have ptr := inside tail m r
    have val : fence H tail m (fence H tail m j).toNat = m (m j).toNat :=
      (congrArg (fun i : Int => fence H tail m i.toNat) ptr).trans (inside tail _ a)
    rw [update _ _ d,← val]
    exact .load d r (by rw [ptr]; exact a) (by rw [val]; exact v)
  | @store mem i j r s a v =>
    rw [update _ _ a,← inside tail m r,← inside tail m s]
    exact .store r s (by rw [inside _ _ r]; exact a) (by rw [inside _ _ s]; exact v)

theorem eval {c : Cmd} {l : Nat} (tail : Mem) (h : Eval H W c m t l) :
    Eval H W c (fence H tail m) (fence H tail t) l := by
  induction h with
  | skip => exact .skip _
  | op e => exact .op (single tail e)
  | seq _ _ a b => exact a.seq b
  | thenPos r yes _ s no ih =>
    exact .thenPos r (by rwa [inside _ _ r]) ih s (by rwa [inside _ _ s])
  | elseNonpos r no _ ih => exact .elseNonpos r (by rwa [inside _ _ r]) ih
  | done r no => exact .done r (by rwa [inside _ _ r])
  | again r yes _ s no _ a b =>
    exact .again r (by rwa [inside _ _ r]) a s (by rwa [inside _ _ s]) b

end Fence
end MSSC.Edition2
